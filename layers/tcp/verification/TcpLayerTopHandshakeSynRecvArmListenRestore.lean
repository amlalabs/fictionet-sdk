import TcpLayerTopHandshakeSynRecvArmListenBase
import TcpLayerTopHandshakeSynRecvArmListenTimes
import TcpLayerTopHandshakeSynRecvEndNextCases
import TcpLayerTopTimersTickCalmMask
import TcpLayerTopCloseArriveCommon

/-! # A SYN-RECEIVED row reopened from TIME-WAIT back to TIME-WAIT: the arrival's obligation

RFC 6191 and RFC 9293 §3.10.7.4 (second and fourth checks): a SYN-RECEIVED
row reopened from TIME-WAIT that takes an <RST> at RCV.NXT, or a SYN at or
past it, returns to the saved TIME-WAIT state (`arrive.Conn.restore_time_wait`).

`arm_toListen_restore` proves `ArriveObl` for such an arrival from the front
(`SynRecvFront`), the classifier's `toListenRestore` outcome on the row after
its clock step (its decision `x` with `RecvOk`, and the row `c'` that
`restore_time_wait` returns), and the reset ring's answer that the row would
not owe a reset when the ring is full (`hwr`). The host step is
`arrive_toListen_restore_step_rel`. The TIME-WAIT log's times are no later
than the host clock (`ClockInv.host_time_le`, read through the record's
`HostReads`), so no later than the row's stepped clock `eff`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvArmListenBase
open TcpLayerTopHandshakeSynRecvArmListenTimes
open TcpLayerTopHandshakeSynRecvEndNextResumed

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmListenRestore

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- A SYN-RECEIVED row reopened from TIME-WAIT whose `toListen` arrival
returns it to TIME-WAIT meets the arrival's obligation. -/
theorem arm_toListen_restore_taken {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenRestore` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : arrive.Conn.restore_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } = ok c') :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key s l h now b := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hb, hfits, hret, hdisp, hxt⟩ := arm_inputs F hR hRows hft hm hbelow_eq hloc_eq hretRoute
    hx_arr hx_bytes hx_t
  have hneClosed : row.state ≠ .Closed := by rw [hsr]; intro impossible; cases impossible
  have active : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, hneClosed, by rw [hcs_nm]; simp, hm⟩
  obtain ⟨_, _, sv, _, _, present, _, saved⟩ := savedTw_of_rowsInv hRows active hftw
  -- The saved TIME-WAIT incarnation owes no keep-alive (`SavedRestoreWf.probe_clear`).
  have restoreWf : TcpLayerTopTimersTickSlot.SavedRestoreWf sv row.now.val := by
    have body := saved
    unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
    dsimp only at body
    repeat (first | exact body | replace body := body.2)
  have noProbe : sv.keep_alive_owed = .No := restoreWf.probe_clear
  let timed := { row with now := eff }
  obtain ⟨mask, restore, hmask, refresh⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst timed sv present
  rw [restore] at hrow
  obtain rfl := ok_inj hrow
  have hcold : ColdMaskSound (restoredRow timed sv mask) :=
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ refresh).2
  obtain ⟨presentStamp, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hspec := (F.take_spec hsr false presentStamp ecr hmarks hwr).2 (fun h0 => by cases h0.2)
  let tos := (restoredRow timed sv mask).tos &&& 252#u8
  have hrm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (restoredRow timed sv mask) tos row.settings.hop_limit :=
    ⟨(fun h0 => by rcases h0 with h0 | h0 <;> cases h0),
      fun _ => ⟨TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec _ _ _ _ _, rfl⟩⟩
  have htk := (hspec .None _ tos _ _ hopen hrm
    ⟨(fun h0 => by have h1 := h0.2; cases h1), fun _ => rfl⟩).1 rfl
  have hn : row.now.val ≤ eff.val :=
    Nat.le_trans (hrel.clock_inv.row_now_le at_ row hslot) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
  have hclk2 : s2.clock.val = max now.val s.clock.val := by rw [F.clock2]; exact F.eff_eq
  have hrep : (row.reports.pending || s2.reports_owed) = s.reports_owed :=
    reports_back hrel.host_queue hslot _ F.reports_owed
  -- The TIME-WAIT log's times are no later than the host clock, so than `eff`.
  have htimes : ∀ pre prev, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
      ∀ ev ∈ prev.proto, ev.time ≤ eff.val := by
    intro pre prev hcs ev hev
    have hprev : prev ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
    have hent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR
      hrel.clock_inv.host_time_le hm.in_names prev hprev
    have hle := proj_time_le hent ev hev
    rw [F.eff_eq]
    exact Nat.le_trans hle (Nat.le_max_right _ _)
  refine ⟨_, [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip],
    htake_arr _ _ htk, ?_⟩
  exact TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_restore_step_rel (b := b) sv mask present
    hrel hR hRows hNB hDue hslot hsr hftw hcs_nm hm hx_act hxt hb hfits
    hret hdisp hchallenge hrecv hclk2 F.owed F.owed_start F.owed_len F.key_eq F.turn hrep F.advice_owed
    F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) eff hn
    (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) (F.back_at _) noProbe hmask
    (fun pre prev hcs => ⟨rxs_dropLast_time_le (htimes pre prev hcs),
      lastKeepAliveTime_dropLast_le (htimes pre prev hcs)⟩)
    hcold

/-- The taken step supplies the public arrival obligation. -/
theorem arm_toListen_restore {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenRestore` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : arrive.Conn.restore_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } = ok c') :
    ArriveObl mem laws config key s l h now b :=
    (@arm_toListen_restore_taken M Bf Rn Rw Ow mem laws config key s l h now b srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends F hrel cs hR hRows hNB hDue hslot hsr
    hftw init inc hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr c' hopen x hx_arr
    hx_bytes hx_t hx_act hchallenge hrecv hrow).toArriveObl

#print axioms arm_toListen_restore

end TcpLayerTopHandshakeSynRecvArmListenRestore
