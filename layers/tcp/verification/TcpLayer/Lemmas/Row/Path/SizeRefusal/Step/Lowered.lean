import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NativeRun
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Match
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Record
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.RowRecords
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Retry
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.PathLimit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Lifecycle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.LimitSegment
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused

/-! # The `TcpTopInvPlus` step of a size refusal that lowers the send MSS

The case `pathLimited … (lost := false)` of `Layer.unsent` on a chosen row:
`limit_segment (Limit::Segment limit)` lowers the row's send MSS, the chosen
segment is cleared and the clock is stepped; nothing is sent. The statement is
the `TooLarge` instance of `TimerRowUnsentPlus` with that native outcome, and
two facts about the selected connection's current log under every reading
the row invariants admit: it does not end in an `.icmp` entry (the case of an
ICMP entry last waits on the `IcmpPathMtuOk` attribution decision), and it has
protocol events or owns its OPEN (`lowersPath_hostReads_eq_any`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowPath
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey}

/-- A size refusal of the chosen row whose limit lowers its send MSS keeps
`TcpTopInvPlus`, with events at the call. -/
theorem size_refusal_send_lowered_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey s' (l ++ es) h)
    (limit : U32) (row w : conn.Conn Bf Rn)
    (hslot : SlotSome mem s' at_ row)
    (hrun : icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (.Segment limit) 0#u16 0#u16 = ok w)
    (lowered : w.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss)
    (notAfterIcmp : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      RowsInv mem laws config key cookieKey s' cs (l ++ es) →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      ∀ t ie, (entries inc.log).getLast? ≠ some (.icmp t ie))
    (opened : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      RowsInv mem laws config key cookieKey s' cs (l ++ es) →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      inc.proto ≠ [] ∨ ∃ e ∈ inc.own, e.isOpen = true) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ s'' es', m.LayerInst.unsent s' now (.TooLarge limit) = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro m r
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  obtain ⟨o_mut, back, hread_mut, hmut⟩ := laws.rows.1 s'.rows at_
  rw [hr_at] at hread_mut
  obtain rfl := (TcpLayerScoreboard.ok_inj hread_mut).symm
  have run := unsent_too_large_lowered mem s' now limit at_ row w back selected hmut hrun lowered
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 s'.rows at_ row back hmut w
  have rel := H.toRel
  have rel' := H'.toRel
  obtain ⟨row0, hslot0, ready0, _, _, _, heff_eq, _, tos, _, hsend, htos_div, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  -- the host after the step: the row written back, nothing chosen, the clock as it was
  let s'' : Tcp M Bf Rn Rw Ow := { s' with rows := back (some w), prepared := .Nothing }
  have clockAt : callTime now ≤ s'.clock.val := by
    have v := congrArg UScalar.val heff_eq
    rw [TcpLayerStepClock.effNow_val] at v
    omega
  have hunsent : m.LayerInst.unsent s' now (.TooLarge limit) = ok s'' := by
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s' now
      (.TooLarge limit) = ok s''
    rw [run, TcpLayerStepClock.step_clock_of_le mem s'' now clockAt, bind_ok]
    rfl
  have hr''_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows at_ =
      ok (some w) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some w)) at_ = _
    rw [hread_back at_]; simp
  have hcnt'' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok cnt :=
    hcnt_back.trans hcnt
  have hslot'' : SlotSome mem s'' at_ w := ⟨cnt, hcnt'', hat_lt, hr''_at⟩
  -- the reading, the row and its last log
  obtain ⟨cs, hR, hRowsP, hNB, hDue⟩ := H'.witness
  have hRows := hRowsP.1
  set nm := slotRecordId at_ row with hnm
  have hft : HasFourTuple row.state := ready0.live
  have hf_i := (hRows.slot_wf at_ row hslot).connected hft
  obtain ⟨inc, hlast_inc, hrm0, _⟩ := hf_i.matched
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq hft
  have hci := rel'.clock_inv
  set t := s'.clock.val with ht
  have recorded : inc ∈ cs nm := by rw [hcs_nm]; simp
  have named : nm ∈ names (toHostLog (l ++ es)) := hrm0.in_names
  obtain ⟨net, networkRead, _, trace⟩ := (hR.1 nm named).2.2.2.2.2.2.2.2 inc recorded
  -- the segment IP refused, as the emission would have written it
  let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0 : out0.length = hd.len.val := by
    show out0.val.length = hd.len.val
    simp [out0]
  obtain ⟨_, out', row1, _, _, hout'_len, hslot1, _, _, _, hwr, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec now hd at_ out0 rel prep selected rel' hout0
  have ⟨_, _, _, hr1_at⟩ := hslot1
  have hrow1_eq : row1 = row := Option.some.inj (ok_inj (hr1_at.symm.trans hr_at))
  subst row1
  obtain ⟨seg, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_wire_spec now hd at_ row inc.pair out0 out' rel prep
      selected rel' hslot hpair_eq hout'_len hwr
  let more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row
        s'.built.plan.seq seg
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
  -- TIME-WAIT
  by_cases tw : row.state = .TimeWait
  · sorry
  have live : row.state ≠ .TimeWait := tw
  -- the native write
  have segRun := limit_segment_effect mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row limit 0#u16 0#u16 w hrun
  have loweredVal : w.agreed.send_mss.val < row.agreed.send_mss.val := lowered
  obtain ⟨atLeast, write⟩ : 48 ≤ limit.val - 20 ∧
      SegmentLimitWrite row w limit.val (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
    rcases segRun.write with ⟨same, _⟩ | written
    · subst same; exact (Nat.lt_irrefl _ loweredVal).elim
    · exact written
  have unaMax : row.send.una.val ≤ row.send.max.val :=
    Nat.le_trans hf_i.una_le_next hf_i.next_le_max
  obtain ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, mssEq, cutWindow, cutMssLe,
    cutCwndLe, cutPos, cutFloor, cutOneSegment, rowShape⟩ :=
    write.cut_facts atLeast hf_i.max_lt_limit unaMax
  have window : PathMtuWindow row congestionMss congestionWindow := by
    obtain ⟨_, _, cmss, _, _, _, _, _, _, _, _, _, nativeWindow, shape⟩ := id write
    have sameMss : cmss = congestionMss := by
      have a : w.congestion.mss = cmss := by rw [shape]
      have b : w.congestion.mss = congestionMss := by rw [rowShape]
      exact a.symm.trans b
    have sameWindow : w.congestion.cwnd = congestionWindow := by rw [rowShape]
    rw [← sameMss, ← sameWindow]
    exact nativeWindow
  have sendRead : w.agreed.send_mss = sendMss := by rw [rowShape]
  have exactMss : sendMss.val ≤ row.agreed.send_mss.val := by
    rw [← sendRead]; exact Nat.le_of_lt loweredVal
  have fitsLe : row.agreed.send_mss.val ≤ row.congestion.mss.val →
      sendMss.val ≤ congestionMss.val := by
    intro fits
    have smss := write.send_mss_val
    have cmss := write.congestion_mss_val
    have a : w.agreed.send_mss = sendMss := sendRead
    have b : w.congestion.mss = congestionMss := by rw [rowShape]
    rw [a] at smss; rw [b] at cmss
    omega
  -- the record after the reduction
  have pathCong : RowPathCong row inc := hRowsP.path hslot hlast_inc
  have routes := TcpLayerTopRouteFree.routeFree_of_kept rel'.kept.below rel'.kept.above hR
    named inc recorded
  have logTime : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ t :=
    hci.host_time_le
  obtain ⟨lowers, current, hR', nextPending, observedNow, establishedTail, nativeRecord,
      nextRoom⟩ :=
    size_record_step config.receive_bytes key hR named hcs_nm hrm0 pathCong hft live routes
      hRows.handOffs_complete t logTime limit.val atLeast write loweredVal
      (notAfterIcmp cs inc hRows hlast_inc)
  set next := sizeNext inc t limit.val current with hnext
  set cs' := Function.update cs nm (init ++ [next]) with hcs'
  set es' := sizeCalls nm inc.pair t limit.val tx more current with hes'
  have hR'' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ es')) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, hes', sizeCalls_hostLog]
    exact hR'
  sorry

end TcpLayerSizeRefusal
