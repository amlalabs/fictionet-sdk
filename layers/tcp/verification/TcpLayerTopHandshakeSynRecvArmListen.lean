import TcpLayerTopHandshakeSynRecvArmListenBase
import TcpLayerTopHandshakeSynRecvClose

/-! # A passive SYN-RECEIVED row back to LISTEN: the arrival's obligation

RFC 9293 §3.10.7.4, second and fourth checks: a passively opened
SYN-RECEIVED row that takes an <RST> at RCV.NXT, or a SYN at or past it,
returns to LISTEN (`arrive.Conn.listen_again`; through `reset` for the <RST>,
which refreshes the cold mask). The host then settles the return
(`Tcp.settle_listen`): with no other row listening on an overlapping bound of
the port the row stays in LISTEN; with one it is closed in place.

`arm_toListen_passive` proves `ArriveObl` for such an arrival from the front
(`SynRecvFront`), the classifier's `toListenPassive` outcome on the row after
its clock step (its decision `x` with `RecvOk`, and the row `c'`), and the
reset ring's answer that the row would not owe a reset when the ring is full
(`hwr`). The host steps are `arrive_toListen_listen_step_rel` and
`arrive_toListen_close_step_rel`.

* `passive_row_form`: the classifier's row for either check is
  `listenRow` with a cold mask whose `COLD_DEFERRED` bit is clear and that is
  sound.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvArmListenBase
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmListen

open TcpLayerArrive (ok_inj)

/-- The row the classifier's `toListenPassive` outcome gives, for an <RST> or
a SYN: `listenRow` with a sound cold mask whose `COLD_DEFERRED` bit is clear. -/
theorem passive_row_form {Bf Rn : Type} {c c' : conn.Conn Bf Rn} {rst : Bool}
    (hcold : ColdMaskSound c)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (rst = false → c' = listenRow c rs') ∧
      (rst = true →
        ∃ m : U8, c' = { listenRow c rs' with incarnation.cold_mask := m, changed := true } ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    ∃ (rs' : conn.ReopenState) (cm : U8) (ch : Bool),
      c' = { listenRow c rs' with incarnation.cold_mask := cm, changed := ch } ∧
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c' := by
  obtain ⟨rs', h1, h2, hnr, hr⟩ := hrow
  cases hrst : rst with
  | false =>
    obtain rfl := hnr hrst
    exact ⟨rs', (listenRow c rs').cold_mask, (listenRow c rs').changed, rfl, h1, h2,
      TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred c rs',
      TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_cold c rs' h1 hcold⟩
  | true =>
    obtain ⟨m, rfl, hd, hc⟩ := hr hrst
    exact ⟨rs', m, true, rfl, h1, h2, hd, hc⟩

variable {M Bf Rn Rw Ow : Type}

/-- A passive SYN-RECEIVED row's `toListen` arrival meets the arrival's
obligation: the row returns to LISTEN, or is closed when another row listens
on an overlapping bound of its port. -/
theorem arm_toListen_passive {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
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
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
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
    -- The row's step and the classifier's `toListenPassive` outcome on it.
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
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (seg.header.flags.rst = false → c' = listenRow { row with now := eff } rs') ∧
      (seg.header.flags.rst = true →
        ∃ m : U8, c' = { listenRow { row with now := eff } rs' with incarnation.cold_mask := m, changed := true } ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    ArriveObl mem laws config key s l h now b := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hb, hfits, hret, hdisp, hxt⟩ := arm_inputs F hR hRows hft hm hbelow_eq hloc_eq hretRoute
    hx_arr hx_bytes hx_t
  obtain ⟨rs', cm, ch, rfl, hrs1, hrs2, hcm, hcold⟩ :=
    passive_row_form (c := { row with now := eff }) (by exact hRows.cold_mask_sound at_ row hslot) hrow
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hspec := (F.take_spec hsr false present ecr hmarks hwr).2 (fun h0 => by cases h0.2)
  have hrm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { listenRow { row with now := eff } rs' with incarnation.cold_mask := cm, changed := ch } 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => (h0.2 rfl).elim⟩
  have hn : row.now.val ≤ eff.val :=
    Nat.le_trans (hrel.clock_inv.row_now_le at_ row hslot) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
  have hclk2 : s2.clock.val = max now.val s.clock.val := by rw [F.clock2]; exact F.eff_eq
  have hrep : (row.reports.pending || s2.reports_owed) = s.reports_owed :=
    reports_back hrel.host_queue hslot _ F.reports_owed
  by_cases hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound
  · -- Another row listens on an overlapping bound: the LISTEN row is closed in place.
    have hcl := TcpLayerTopCloseSpec.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { listenRow { row with now := eff } rs' with incarnation.cold_mask := cm, changed := ch }
    obtain ⟨back3, hmut3, hsettle⟩ := TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec laws
      { s2 with rows := back2 (some { listenRow { row with now := eff } rs' with incarnation.cold_mask := cm, changed := ch }) }
      at_ _ (TcpLayerTopHandshakeSynRecvClose.closeListenRow
        { listenRow { row with now := eff } rs' with incarnation.cold_mask := cm, changed := ch })
      (slotSome_back F hslot _ _ rfl) ((listenConflict_back_iff F _ _ rfl _ _).mpr hconf) hcl
    obtain ⟨hcnt3, hrow3⟩ := laws.rows.2.1 _ at_ _ back3 hmut3
      (TcpLayerTopHandshakeSynRecvClose.closeListenRow
        { listenRow { row with now := eff } rs' with incarnation.cold_mask := cm, changed := ch })
    have htk := (hspec .None _ 0#u8 none _ hopen hrm ⟨fun _ => ⟨true, hsettle⟩,
      fun hn0 => (hn0 ⟨hsr, rfl⟩).elim⟩).1 rfl
    refine arriveObl_of_step (es := [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip]) htake_arr htk ?_
    exact TcpLayerTopHandshakeSynRecvClose.arrive_toListen_close_step_rel_cm rs' hrel hR hRows hNB hDue
      hslot hsr hop htw hcs_nm hm hx_act hxt hb hfits hret hdisp hchallenge hrecv hclk2 F.owed F.owed_start
      F.owed_len F.key_eq F.turn hrep F.advice_owed F.deferred_mask F.deferred_at
      (hcnt3.trans (F.back_count _))
      (fun j hj => (hrow3 j).trans (by simp only [hj, ↓reduceIte]; exact F.back_other _ j hj))
      ((hrow3 at_).trans (by split <;> rename_i hc <;> first | rfl | exact absurd rfl hc))
      eff (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) cm ch hcold hconf hcl
  · -- No conflicting listener: the row stays in LISTEN.
    have hkeep := TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec laws
      { s2 with rows := back2 (some { listenRow { row with now := eff } rs' with incarnation.cold_mask := cm, changed := ch }) }
      at_ _ (slotSome_back F hslot _ _ rfl)
      (fun hc => hconf ((listenConflict_back_iff F _ _ rfl _ _).mp hc))
    have htk := (hspec .None _ 0#u8 none _ hopen hrm ⟨fun _ => ⟨false, hkeep⟩,
      fun hn0 => (hn0 ⟨hsr, rfl⟩).elim⟩).1 rfl
    refine arriveObl_of_step (es := [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip]) htake_arr htk ?_
    exact TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_listen_step_rel_cm rs' hrel hR hRows hNB
      hDue hslot hsr hop htw hcs_nm hm hx_act hxt hb hfits hret hdisp hchallenge hrecv hclk2 F.owed F.owed_start
      F.owed_len F.key_eq F.turn hrep F.advice_owed F.deferred_mask F.deferred_at (F.back_count _)
      (F.back_other _) eff hn (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) cm ch hcm hcold (F.back_at _) ⟨hrs1, hrs2⟩
      (TcpLayerTopHandshakeSynRecvSettle.no_conflict_both s at_ row hconf)

#print axioms arm_toListen_passive

end TcpLayerTopHandshakeSynRecvArmListen
