import TcpLayerTopRowsInvPlusArriveSynRecv
import TcpLayerTopHandshakeSynRecvUnsentArms
import TcpLayerTopHandshakeSynRecvArmOtherNonProc
import TcpLayerTopHandshakeSynRecvArmRst

/-! # Carried arms of the matched `SYN-RECEIVED` arrival (`TcpLayerTopRowsInvPlusArriveSynRecvArms`)

The arms of `TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_of_outcome_selected` and
`TcpLayerTopHandshakeSynRecvDispatchOutcome.synRecv_of_outcome` over the carried relation
(`TakenArriveOblPlus`): each is its plain arm with the host step replaced by its carried form
in `TcpLayerTopRowsInvPlusArriveSynRecv`.

* `unsent_arm_nonProc_taken_plus`: `unsent_arm_nonProc_taken` through
  `synRecv_nonProcess_step_plus`, the challenge and ECN-Echo state of the row by
  `nonProcExtra_of_unsent_run`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvUnsentClassify
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenArriveOblPlus synRecv_nonProcess_step_plus
  nonProcExtra_of_unsent_run synRecv_reset_step_plus nonProcExtra_of_sr_run synRecv_connRst_step_plus)
open TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvUnsentArms (tsSync_unsent)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvArms

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow Ls : Type}

/-! ## A segment the unsent row drops -/

/-- **Carried unsent drop / ACK** (see the module comment). -/
theorem unsent_arm_nonProc_taken_plus {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {c' : conn.Conn Bf Rn} {rs : ReceiveState}
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    -- the run as the classifier read it, the segment, and the throttle's reading
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (.None, c'))
    (hsegrel : SegRel sg seg)
    (hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false)
    (act : RxAction) (throttled : Bool)
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log)
      (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrow : NonProcRow { row with now := eff } c')
    (hece : c'.ecn.ece_owed = (row.ecn.ece_owed || false))
    (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
    (hthrottle : throttled = true → act = .dropSilent ∧
      ∃ challenged, conn.Conn.owe_challenge_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  obtain ⟨hwin, hcnt⟩ := (hRowsPlus.reads hslot hlast).challenge_sync hft
  have hextra := nonProcExtra_of_unsent_run (net := netSwap (netOf net))
    (rb := config.receive_bytes) (key := key) segIn.ip uenv hsegrel rfl
    (Nat.le_trans hwin hle) hcnt hgen hact hdisc hrecvN hrow hece hthrottle
  obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
      c' = owing { row with now := eff } ak ow ch ece cm := ⟨_, _, _, _, _, hrow.eq⟩
  have htk := synRecv_take_none F hsr wr hrw hnot hopen (by
    show row.state ≠ .Listen; rw [hsr]; intro h0; cases h0)
  have harr := htake_arr _ _ htk
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair act false rs.queued none
  have H := synRecv_nonProcess_step_plus
    (x := openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled)
    (m := segIn.ip)
    (s' := { ({ s2 with rows := back2 (some (owing { row with now := eff } ak ow ch ece cm)) } :
      Tcp M Bf Rn Rw Ow Ls) with
        reports_owed := (owing { row with now := eff } ak ow ch ece cm).reports.pending || s2.reports_owed })
    eff ak ow ch ece cm hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm (hact.symm)
    (crossingSynAck_unsent _ _ uenv.syns)
    (fun rs' hrs' => by rw [uenv.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
    hxt hb hfits hretR hdisp hchallenge
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn
    (by
      show (row.reports.pending || s2.reports_owed) = s.reports_owed
      rw [F.reports_owed]
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := hRel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this)
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    hrow.challenge_le
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
    hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
    (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2)
    (fun hst => tsSync_unsent hm hsr uenv.syns _ eff.val hle hst) ?hece hextra hrow.limited
  case hece =>
    show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
    rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
    simp only [openRxWithThrottle, openRx]
    have hece' : ece = (row.ecn.ece_owed || false) := hece
    have hbeq : (act == .process) = false := by simpa using hne
    simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
    rw [hece', Bool.or_false]
    exact (hm.ecn_sync hft).2.2.2.1
  obtain ⟨hR1, hAt, hOT⟩ := H
  exact ⟨_, _, harr, hR1, hAt, hOT⟩

/-! ## An <RST> that resets the actively opened unsent row -/

/-- **Carried unsent reset**: `unsent_arm_reset_taken` through `synRecv_reset_step_plus`. -/
theorem unsent_arm_reset_taken_plus {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {rs : ReceiveState} {m : U8} {rs' : conn.ReopenState}
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, refusedRow { row with now := eff } m rs'))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .reset false rs.queued none))
    (hcold : ColdMaskSound (refusedRow { row with now := eff } m rs'))
    (hm0 : (m.val &&& conn.COLD_DEFERRED.val) = 0) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hwf := hRows.slot_wf at_ row hslot
  have htk := synRecv_take_none F hsr wr hrw hnot hopen (by
    show conn.State.Closed ≠ .Listen; intro h0; cases h0)
  have harr := htake_arr _ _ htk
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair .reset false rs.queued none
  obtain ⟨hR1, hAt, hOT⟩ := synRecv_reset_step_plus
    (x := openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      .reset false rs.queued none)
    (m := segIn.ip)
    (row' := refusedRow { row with now := eff } m rs')
    (s' := { ({ s2 with rows := back2 (some (refusedRow { row with now := eff } m rs')) } :
      Tcp M Bf Rn Rw Ow Ls) with
        reports_owed := (refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
    hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm rfl
    hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx])
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    rfl rfl
    (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false
        rw [hlive])
    rfl
    (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    uenv.challenge_le rfl rfl rfl rfl
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.recv_ring)
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.send_ring)
    rfl rfl rfl rfl rfl rfl hm0 hcold
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
  exact ⟨_, _, harr, hR1, hAt, hOT⟩

/-! ## A segment the sent row drops -/

/-- **Carried drop / ACK on a sent row**: `synRecv_arm_nonProc` through
`synRecv_nonProcess_step_plus`, the row's challenge and ECN-Echo state by `nonProcExtra_of_sr_run`. -/
theorem synRecv_arm_nonProc_taken_plus {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    -- The reset ring has room or the row would owe no reset.
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    -- The row's step and the classifier's `nonProc` outcome.
    {c' : conn.Conn Bf Rn} {rs : ReceiveState}
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    (act : RxAction) (ceHon throttled : Bool)
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log)
      (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act ceHon rs.queued none throttled))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act ceHon rs.queued none throttled))
    (hrow : NonProcRow { row with now := eff } c')
    (hece : c'.ecn.ece_owed = (row.ecn.ece_owed || ceHon))
    (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
    (hnc : crossingSynAck inc.proto
      (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act ceHon rs.queued none throttled) = false)
    -- the SYN,ACK sent, the run as the classifier read it, the segment, no crossing mark,
    -- and the throttle's reading
    (hsent : row.send.iss.val < row.send.max.val)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (.None, c'))
    (hsegrel : SegRel sg seg)
    (_hnotCross : ¬ TcpLayerTopHandshakeSynRecvClassify.CrossingTimestampOutcome
      { row with now := eff } c' sg (arrOf srcA dstA segIn seg).arrival .None)
    (hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false)
    (hthrottle : throttled = true → act = .dropSilent ∧ ceHon = false ∧
      ∃ challenged, conn.Conn.owe_challenge_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have hft0 : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hwin, hcnt⟩ := (hRowsPlus.reads hslot hlast).challenge_sync hft0
  have hle0 : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
    (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hle0
  have wf0 := timedSlot
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rttConfig, rtt, _, _, _, _, _, _, _,
    congestion, _⟩ := hConnected (by show HasFourTuple row.state; exact hft0)
  have hextra := nonProcExtra_of_sr_run (net := netSwap (netOf net))
    (rb := config.receive_bytes) (key := key) segIn.ip env sendRing board congestion rttConfig rtt
    hsegrel rfl hsent (Nat.le_trans hwin hle0) hcnt hgen hact hdisc (fun _ => hrecvN)
    (show c'.state = _ from congrArg (·.state) hrow.eq) hthrottle
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
      c' = owing { row with now := eff } ak ow ch ece cm := ⟨_, _, _, _, _, hrow.eq⟩
  -- The take writes the row back.
  have htk := synRecv_take_none F hsr wr hrw hnot hopen (by
    show row.state ≠ .Listen; rw [hsr]; intro h0; cases h0)
  have harr := htake_arr _ _ htk
  -- The decision's host-side facts.
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair act ceHon rs.queued none
  have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn { row with now := eff } = true := by
    intro hst
    show (match row.agreed.stamps with | .On => true | .Off => false) = true
    rw [hst]
  have H := synRecv_nonProcess_step_plus
    (x := openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival act ceHon
      rs.queued none throttled)
    (m := segIn.ip)
    (s' := { ({ s2 with rows := back2 (some (owing { row with now := eff } ak ow ch ece cm)) } :
      Tcp M Bf Rn Rw Ow Ls) with
        reports_owed := (owing { row with now := eff } ak ow ch ece cm).reports.pending || s2.reports_owed })
    eff ak ow ch ece cm hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm (hact.symm)
    hnc
    (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
    hxt hb hfits hretR hdisp hchallenge
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn
    (by
      show (row.reports.pending || s2.reports_owed) = s.reports_owed
      rw [F.reports_owed]
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := hRel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this)
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    hrow.challenge_le
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
    hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
    (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) ?hts ?hece hextra hrow.limited
  case hts =>
    -- Timestamps: the row's timestamp fields are unchanged and its clock did not go back.
    intro hst tc htc
    have hT := tsState_snoc_open_stay inc.agreed inc.proto { row with now := eff }
      (owing { row with now := eff } ak ow ch ece cm) _
      (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
      env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _) (hon_of hst) tc htc
    have hts := hm.ts_sync hft hst
    obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 (by rw [hsr]; intro h0; cases h0))
    have h6 := hts.2.2.2.2.2.2 tc0 htc0
    exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
  case hece =>
    -- ECN-Echo: set when the CE mark was honored, else as before.
    show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
    rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
    simp only [openRxWithThrottle, openRx]
    have hece' : ece = (row.ecn.ece_owed || ceHon) := hece
    have hbeq : (act == .process) = false := by simpa using hne
    cases ceHon with
    | true => simp [hece']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
      rw [hece', Bool.or_false]
      exact (hm.ecn_sync hft).2.2.2.1
  obtain ⟨hR1, hAt, hOT⟩ := H
  exact ⟨_, _, harr, hR1, hAt, hOT⟩


/-! ## An <RST> that resets the actively opened sent row -/

/-- **Carried reset on a sent row**: `synRecv_arm_reset` through `synRecv_reset_step_plus`. -/
theorem synRecv_arm_reset_taken_plus {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    -- The reset ring has room or the row would owe no reset.
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    -- The row's step and the classifier's `reset` outcome.
    {rs : ReceiveState} {m : U8} {rs' : conn.ReopenState}
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, refusedRow { row with now := eff } m rs'))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .reset false rs.queued none))
    (hcold : ColdMaskSound (refusedRow { row with now := eff } m rs'))
    (hm0 : (m.val &&& conn.COLD_DEFERRED.val) = 0) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hwf := hRows.slot_wf at_ row hslot
  -- The take writes the closed row back.
  have htk := synRecv_take_none F hsr wr hrw hnot hopen (by
    show conn.State.Closed ≠ .Listen; intro h0; cases h0)
  have harr := htake_arr _ _ htk
  -- The decision's host-side facts.
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair .reset false rs.queued none
  obtain ⟨hR1, hAt, hOT⟩ := synRecv_reset_step_plus
    (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .reset false
      rs.queued none)
    (m := segIn.ip)
    (row' := refusedRow { row with now := eff } m rs')
    (s' := { ({ s2 with rows := back2 (some (refusedRow { row with now := eff } m rs')) } :
      Tcp M Bf Rn Rw Ow Ls) with
        reports_owed := (refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
    hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm rfl
    hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx])
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    rfl rfl
    (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false
        rw [hlive])
    rfl
    (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    env.challenge_le rfl rfl rfl rfl
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.recv_ring)
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.send_ring)
    rfl rfl rfl rfl rfl rfl hm0 hcold
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
  exact ⟨_, _, harr, hR1, hAt, hOT⟩

set_option linter.unusedSimpArgs false in
/-- **Carried replyRst on a sent row**: `arrive_replyRst_synRecv_arm` through
`synRecv_connRst_step_plus` (the reset's TSval, `resetTsval_ok`). -/
theorem synRecv_arm_replyRst_taken_plus {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {netR : Network} {rs : ReceiveState}
    (hrel : TcpTopRel mem laws config key s l h)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hsr : row.state = .SynReceived)
    (hslot : SlotSome mem s at_ row)
    -- The datagram (`TargetsRow`) and what the host reads of it:
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hbelow : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hroute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (hseg_ack : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    -- The reset ring has room:
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    -- The record's last log, as the invariant gives it:
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnetR : network inc.pair = some netR)
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    -- The classifier's `replyRst` outcome on the row after its clock step:
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.Reset sg.ack, { row with now := eff, owes := row.ack_owed || row.owes }))
    (hrecv : RecvOk netR (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyRst false rs.queued none))
    (hack : seg.header.flags.ack = true)
    (hnc : crossingSynAck inc.proto
      (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyRst false rs.queued none) = false) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hclk := hrel.clock_inv
  have heff_le : s.clock.val ≤ eff.val := by rw [F.eff_eq]; exact Nat.le_max_right _ _
  have hn : row.now.val ≤ eff.val := Nat.le_trans (hclk.row_now_le at_ row hslot) heff_le
  have hpair : (arrOf srcA dstA segIn seg).pair = inc.pair := F.pair_eq.trans (hm.pair_eq hft)
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  -- The row the arrival leaves, and the host before the reset is queued.
  let c1' : conn.Conn Bf Rn := { row with now := eff, owes := row.ack_owed || row.owes }
  let s3 : Tcp M Bf Rn Rw Ow Ls := { s2 with rows := back2 (some c1') }
  let s3' : Tcp M Bf Rn Rw Ow Ls := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
  have hcap_pos : 0 < ((owedLaw laws).view s3'.owed).length := by
    show 0 < ((owedLaw laws).view s2.owed).length
    rw [F.owed]; exact hclk.owed_cap_pos
  have hcap_ok : ((owedLaw laws).view s3'.owed).length ≤ Usize.max / 2 := by
    show ((owedLaw laws).view s2.owed).length ≤ Usize.max / 2
    rw [F.owed]; exact hclk.owed_cap_ok
  have hstart_lt : s3'.owed_start.val < ((owedLaw laws).view s3'.owed).length := by
    show s2.owed_start.val < ((owedLaw laws).view s2.owed).length
    rw [F.owed, F.owed_start]; exact hclk.owed_start_lt
  have hlen_lt : s3'.owed_len.val < ((owedLaw laws).view s3'.owed).length := by
    show s2.owed_len.val < ((owedLaw laws).view s2.owed).length
    rw [F.owed, F.owed_len]; exact hroom
  obtain ⟨s4, howe, rowsEq, keyEq, turnEq, _, _, reportsEq, adviceEq, maskEq, atEq, startEq,
    hcap4, _, hsome4⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3' hcap_pos hcap_ok hstart_lt hlen_lt ends
      (.Reset sg.ack) (row.tos &&& 252#u8) row.hop_limit present
      (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
  have hsome4' := hsome4 (fun h0 => by cases h0)
  dsimp only at hsome4'
  obtain ⟨hlen4, hold4, item, hnew4, hie, hit, hih, hip, hiv, hiec, hseqf⟩ := hsome4'
  obtain ⟨hiseq, hiack, hifl⟩ := hseqf
  -- The take, and the host's answer.
  have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
    fun h0 => by cases h0.2
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro h0
    exfalso
    have h1 := congrArg UScalar.val h0
    rw [Slice.len_val, F.owed, F.owed_len] at h1
    omega
  have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
    have hst1 : c1'.incarnation.state = .SynReceived := hsr
    refine ⟨fun h0 => ?_, fun _ => ⟨tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
    rw [hst1] at h0
    rcases h0 with h0 | h0 <;> cases h0
  have hsettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem s3 at_ { row with now := eff } c1' s3 :=
    ⟨fun h0 => absurd h0.2 (by show row.state ≠ .Listen; rw [hsr]; intro h1; cases h1), fun _ => rfl⟩
  have htake := ((SynRecvFront.take_spec F hsr false present ecr hmarks hrw).2 hnot_full
    (.Reset sg.ack) c1' (row.tos &&& 252#u8) row.hop_limit s3 hopen hmarksR hsettle).2 s4
    (fun h0 => by cases h0) howe
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s4) :=
    TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s s4 now proto dg haddr hnet_of
      hbytes hsyns hce (by rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact htake) hunicast
  -- The host after the reset is queued.
  have h4clk : s4.clock = eff := (owe_with_ts_clock howe).trans F.clock2
  have h4rows : s4.rows = back2 (some c1') := rowsEq
  have h4start : s4.owed_start = s.owed_start := startEq.trans F.owed_start
  have h4key : s4.key = s.key := keyEq.trans F.key_eq
  have h4turn : s4.turn = s.turn := turnEq.trans F.turn
  have h4adv : s4.advice_owed = s.advice_owed := adviceEq.trans F.advice_owed
  have h4dm : s4.deferred_mask = s.deferred_mask := maskEq.trans F.deferred_mask
  have h4da : s4.deferred_at = s.deferred_at := atEq.trans F.deferred_at
  have h4rep : s4.reports_owed = s.reports_owed := by
    rw [reportsEq]
    show (row.reports.pending || s2.reports_owed) = s.reports_owed
    rw [F.reports_owed]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s.reports_owed with
      | true => rfl
      | false =>
        have := hrel.host_queue.reports_owed_sound hro at_ row hslot
        rw [hp] at this; cases this
  have hview : (owedLaw laws).view s3'.owed = (owedLaw laws).view s.owed := by
    show (owedLaw laws).view s2.owed = (owedLaw laws).view s.owed
    rw [F.owed]
  have hstart3 : s3'.owed_start = s.owed_start := F.owed_start
  have hlen3 : s3'.owed_len = s.owed_len := F.owed_len
  rw [hview, hstart3, hlen3] at hold4 hnew4
  rw [hview] at hcap4
  rw [hlen3] at hlen4
  -- The receiver's decision and the step.
  let x : Rx := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
    .replyRst false rs.queued none
  have hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now := F.clock_eq.symm
  have hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) := by
    rw [hbelow, ← hpair, show x.input segIn.ip = segIn from TcpLayerTopHandshakeSynRecvArmOtherRx.input_arrOf _ _ _ _ _ _ _ _ _ _ F.source_eq]; rfl
  have hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      segIn.ip.localAddress = inc.pair.localSocket.address := by
    rw [← hpair]; exact ⟨rfl, rfl, hloc_eq⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) := by
    have hd := (F.dispatch cs hR hRows).1
    rw [hpair] at hd
    exact hd
  have hq : ∀ rs', receiveState inc.agreed inc.proto = some rs' → x.d.queued = rs'.queued := by
    intro rs' h0
    rw [env.rcv] at h0
    obtain rfl := Option.some.inj h0
    rfl
  have hts : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < eff.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
    intro hon tc htc
    have hon' : rxTsOn { row with now := eff } = true := by
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hon]
    have hsync : TsSync { row with now := eff } tc :=
      TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto
        { row with now := eff } { row with now := eff } x
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
        env.ts_some env.ts_sync rfl (by show RxAction.replyRst ≠ .process; decide) rfl rfl rfl
        (Nat.le_refl _) hon' tc htc
    obtain ⟨a1, a2, a3, a4⟩ := hsync
    obtain ⟨hsome, -, -, -, -, -, hall⟩ := hm.ts_sync hft hon
    obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hsome (by rw [hsr]; intro h0; cases h0))
    obtain ⟨-, -, -, -, a5, a6⟩ := hall tc0 htc0
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hece : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true := by
    have h0 : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      have hce0 : x.d.ceHonored = false := rfl
      have hpr : (x.d.action == RxAction.process) = false := rfl
      simp only [hce0, hpr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [h0]
    exact (hm.ecn_sync hft).2.2.2.1
  -- The reset's TSval: the row's timestamp clock with Timestamps in use, else 0.
  have htsv := resetTsval_ok (c := c1') (t := (tcpHostForm config.receive_bytes key).clock l now)
    hRows hslot hm hft (by rw [hsr]; intro h0; cases h0) hnetR hfits.1 hfits.2.1 rfl rfl rfl
    F.clock_eq.symm
  have hitem := owedItem_replyRst_ts item x segIn.ip ((tcpHostForm config.receive_bytes key).clock l now)
    present ecr (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
    hm hft hnetR (by rw [hie]; exact F.row_ends.symm) hit hih hip hiv hiec
    (by
      show seg.header.ack = UInt32.ofNat item.seq.val
      rw [hseg_ack, hiseq, F.sg_fields.2.1])
    hiack hifl hfits.1 hfits.2.1
  have hipf := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x segIn.ip])
  have hstep := synRecv_connRst_step_plus
    (s' := s4) (x := x) (m := segIn.ip) (stamp := rstStamp present ecr)
    (more := rstMore inc x segIn.ip) (item := item) (b := .Upward (.Transport proto dg))
    (tsval := UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c1').val)
    hrel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hnetR rfl hack
    (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2) hnc hq hxt hb hfits
    hroute hdispatch (by simp [x, ChallengeArrivalOk, openRx]) hrecv eff (row.ack_owed || row.owes)
    hn (Nat.le_of_eq (by rw [h4clk])) (fun h0 => by rw [h0, Bool.or_true]) hts hece rfl
    hipf
    (by rw [h4clk]; exact F.eff_eq) h4start hcap4 hlen4 hroom hold4 hnew4 hitem
    h4key h4turn h4rep h4adv h4dm h4da
    (by rw [h4rows]; exact F.back_count c1') (fun j hj => by rw [h4rows]; exact F.back_other c1' j hj)
    (by rw [h4rows]; exact F.back_at c1')
  obtain ⟨hrel4, hat4, hon4⟩ := hstep
  exact ⟨s4, _, harr, hrel4, hat4, hon4⟩

#print axioms unsent_arm_nonProc_taken_plus
#print axioms synRecv_arm_replyRst_taken_plus
#print axioms synRecv_arm_reset_taken_plus
#print axioms synRecv_arm_nonProc_taken_plus
#print axioms unsent_arm_reset_taken_plus

end TcpLayerTopRowsInvPlusArriveSynRecvArms
