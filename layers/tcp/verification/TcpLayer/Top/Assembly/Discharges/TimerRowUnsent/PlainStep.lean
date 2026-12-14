import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainCore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.SetPathFrame

/-! # The plain step of `Layer.unsent` on a chosen row, assembled

`plain_unsent_step`: `plain_unsent_core` with the calls kept and `OnTime`,
for a refusal `f` whose `unsentSeg` is a lawful size refusal under every
reading of the log before it (`sized`: no refusal but a size refusal is
read, and a size refusal must lower no path limit). The row written back may
have its path MSS set to `pm` (`setPath`, a size refusal that keeps the send
MSS writes it before `Conn::sent` runs), given the path facts of the row
after the write (`pathSet`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrameHost (SlotStep active_after active_before other_id_ne names_after recordId_eq)
open TcpLayerTopRowsInvPlus (RowsInvPlus TcpTopInvPlus)
open TcpLayerTopTimersRowEmit (prepare_row_origin_spec)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopFrame (Inc.appendOwn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

/-- `PathLimitOk` across one event that is a lawful size refusal under every
reading of the log before it. -/
theorem pathLimitOk_snoc_read {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {L : List (CallsEv Msg)} {x : CallsEv Msg}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg L cookies)
    (hx : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog L) cs cookies →
      sizeRefusalOk (cfgOf secret) cs (toHostLog L) x) :
    PathLimitOk cfgOf secret tolPpm cfg (L ++ [x]) cookies := by
  intro i y hi cs hr
  by_cases hlt : i < L.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i y hi cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    have atLen : i = L.length := by
      cases hk : i - L.length with
      | zero => omega
      | succ k => rw [hk] at hi; simp at hi
    subst atLen
    rw [Nat.sub_self] at hi
    obtain rfl : y = x := by simpa using hi.symm
    rw [List.take_left' rfl] at hr ⊢
    exact hx cs hr

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The plain step of `Layer.unsent` on a chosen row keeps `TcpTopInvPlus`,
with its events at the call, for any row table that reads as the prepare's
but at the chosen slot and any next turn below the row count. -/
theorem plain_unsent_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (f : Nr) (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (turn' : Usize)
    (turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      0 < n.val → turn'.val < n.val)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRowsP : RowsInvPlus mem laws config key cookieKey deviceMtu s' cs (l ++ es))
    (hNB : NotBeforeInv deviceMtu mem laws s' cs (l ++ es)) (hDue : DueInv deviceMtu mem laws s' cs (l ++ es))
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (pm : U64)
    (pathSet : ∀ (r : conn.Conn Bf Rn) (inc2 : Inc Msg),
      TcpLayerTopRowPath.RowPathCong deviceMtu r inc2 → HasFourTuple r.state →
      r.ends = row.ends → r.agreed = row.agreed → r.congestion.mss = row.congestion.mss →
      r.send_cold.path_mss = row.send_cold.path_mss →
      (∀ (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion),
        TcpLayerTopRowPath.cfgPath deviceMtu rb key v inc2.proto = TcpLayerTopRowPath.cfgPath deviceMtu rb key v inc.proto) →
      TcpLayerTopRowPath.RowPathCong deviceMtu (TcpLayerSentFrame.setPath pm r) inc2)
    (sized : ∀ (cs₀ : Nat → List (Inc Msg)) (tx : Tx) (more : SendMore),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
      sizeRefusalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es))
        (.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpRefusalOf f))) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ after : conn.Conn Bf Rn,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok after ∧
      (TcpLayerTopTimersBurst.unsentAfterSent (TcpLayerTopTimersBurst.planOccupies s'.built.plan)
        after).send_cold.path_mss = row.send_cold.path_mss ∧
      ∃ es', TcpTopInvPlus mem laws config key cookieKey
          deviceMtu { s' with
            rows := back (some (TcpLayerSentFrame.setPath pm
              (TcpLayerTopTimersBurst.unsentAfterSent
                (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after))),
            turn := turn', prepared := .Nothing }
          (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro r
  have hRows := hRowsP.1
  have rel' := H'.toRel
  have hci := rel'.clock_inv
  obtain ⟨row0, hslot0, ready0, _, _, _, heff_eq, _⟩ :=
    prepare_row_origin_spec now hd at_ H.toRel prep selected rel'
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  have four : HasFourTuple row.state := ready0.live
  obtain ⟨after, tx, more, hsent, htx, downOk, P⟩ :=
    plain_unsent_core hd at_ H' f row
      (TcpLayerTopTimersRowEmit.ChosenRow.of_prepare now hd at_ H.toRel prep selected H'.toRel row hslot)
      back backCount backRow turn' turnBound cs hR hRowsP hNB hDue init inc hcs_nm
  refine ⟨after, hsent, P.pathMss, ?_⟩
  set nm := slotRecordId at_ row
  set t := s'.clock.val
  set ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair tx more (tcpRefusalOf f) with hev
  set s'' : Tcp M Bf Rn Rw Ow :=
    { s' with
      rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
        (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after)),
      turn := turn', prepared := .Nothing }
  set inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc [.entry (.sent tx more)]
  have hev_time : ∀ e ∈ ([ev] : List (CallsEv Msg)), e.time = some t := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact congrArg some htx
  have hnd' : NonDecreasing ((l ++ es) ++ [ev]) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hev_time
  obtain ⟨ost, host0, _⟩ := rel'.host_queue.owed_match
  have host' : owedState ((l ++ es) ++ [ev]) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    rfl
  obtain ⟨prs, hprs0, _⟩ := rel'.host_queue.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ [ev]) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    rfl
  have sizedEv : ∀ cs₀, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
      sizeRefusalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es)) ev := by
    intro cs₀ hr₀
    exact sized cs₀ tx more hr₀
  have pathOk : PathLimitOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ es) (tcpCookieTags cookieKey) →
      PathLimitOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        ((l ++ es) ++ [ev]) (tcpCookieTags cookieKey) :=
    fun old => pathLimitOk_snoc_read old sizedEv
  have hKept'' : Kept r tcpReading ((l ++ es) ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) := by
    have hhost2 : r.Allowed ((l ++ es) ++ [ev]) := by
      refine ⟨⟨cs', P.reads⟩, ⟨ost, host'⟩, ⟨prs, hprs'⟩, hnd', ?_,
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
        pathOk rel'.kept.allowed.2.2.2.2.2.2⟩
      exact unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
        (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; exact fun hc => nomatch hc)
    refine TcpLayerTopDataKept.kept_step rel'.kept hhost2 ?_ ?_ ?_ downOk
    · simp [r, tcpHostForm, HostCalls.form, CallsEv.below, tookBelow, tcpReading, ev]
    · simp [r, tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, ev]
    · simp [r, ups, Machines.Calls.Ev.asUp, tcpHostForm, HostCalls.form, CallsEv.up, ev]
  have hnw'' : NoWireClose (toHostLog ((l ++ es) ++ [ev])) :=
    rel'.no_wire_close.appendCalls (NoWireClose.conn (fun _ hc => by cases hc))
  have hnw''_nrc : NoRttClearLog (toHostLog ((l ++ es) ++ [ev])) :=
    rel'.no_rtt_cleared.appendCalls (NoRttClearLog.conn (fun _ hc => by cases hc))
  have hof'' : OpenFirstLog (toHostLog ((l ++ es) ++ [ev])) :=
    rel'.open_first.appendCalls (NoActiveOpen.conn (fun _ _ _ _ hc => by cases hc))
  -- the path MSS written before `Conn::sent` ran
  set row' := TcpLayerTopTimersBurst.unsentAfterSent
    (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after
  have newSlot : SlotSome mem s'' at_ row' := TcpLayerTopFrameHost.slot_at P.step
  have newSelected : cs' (slotRecordId at_ row') = init ++ [inc2] := by
    rw [recordId_eq P.step]; exact P.step.cs'_nm
  have newLast : (cs' (slotRecordId at_ row')).getLast? = some inc2 := by
    rw [newSelected]; simp
  have newFour : HasFourTuple row'.state := P.core.hasFourTuple_iff.mpr four
  have pathLimitSame : ∀ (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion),
      TcpLayerTopRowPath.cfgPath deviceMtu rb key v inc2.proto = TcpLayerTopRowPath.cfgPath deviceMtu rb key v inc.proto := by
    intro rb key v
    unfold TcpLayerTopRowPath.cfgPath
    rw [P.proto]
    exact TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ (fun e member t n => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨nofun, nofun⟩)
  have pathCong := pathSet row' inc2 ((P.records at_ row' newSlot).last inc2 newLast).2.2.1 newFour
    P.core.ends_eq P.core.agreed_eq P.congMss P.pathMss pathLimitSame
  have backAt : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) at_ =
      ok (some x) := by
    intro x; rw [backRow]; simp
  have backOther : ∀ x y j, j ≠ at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some y)) j := by
    intro x y j hj; rw [backRow, backRow]; simp [hj]
  obtain ⟨rows2, records2, notBefore2, due2, clock2, queue2⟩ :=
    TcpLayerSizeRefusal.setPath_frame (s := s'') (t2 := back (some (TcpLayerSentFrame.setPath pm row')))
      pm newSlot (backAt _) ((backCount _).trans (backCount _).symm) (fun j hj => backOther _ _ j hj)
      newSelected newFour pathCong P.reads P.rows P.records P.notBefore P.due P.clock P.queue
  have hPlus'' : TcpTopInvPlus mem laws config key cookieKey
      deviceMtu { s'' with rows := back (some (TcpLayerSentFrame.setPath pm row')) } ((l ++ es) ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) :=
    ⟨hKept'', clock2, queue2, ⟨cs', P.reads, ⟨rows2, records2⟩, notBefore2, due2⟩,
      hnw'', hnw''_nrc, hof''⟩
  have hclk_form : r.clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : r.At (r.clock (l ++ es) now) [ev] := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hev_time
  have hStep := P.step
  have hOnTime : OnTime r (l ++ es) [ev] (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step_path hci hR hRows P.clock P.queue
      P.reads P.rows (le_refl t) (le_refl t) (active_before hStep P.live) hStep.cs_nm
      hStep.cs'_nm hStep.cs'_other (fun n named => (names_after hStep n).mp named)
      hStep.agreed_eq ?_
      (Or.inl ⟨⟨[.sent tx], P.proto,
        (fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc),
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact htx)⟩, P.owns⟩)
      (fun e he _ _ heq => by obtain rfl := List.mem_singleton.mp he; nomatch heq)
      pathOk
    intro j r0 cur hact
    rcases active_after hStep hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨[.sent tx], P.proto,
        fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc⟩,
        recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  exact ⟨[ev], by simpa only [List.append_assoc] using hPlus'', hAt, hOnTime⟩

end TcpLayerTopAssemblyDischarges
