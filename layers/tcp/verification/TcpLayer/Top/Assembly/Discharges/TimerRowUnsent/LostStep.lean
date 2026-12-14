import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PathWriteStep
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainCoreFromPath
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainOutCalls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.LowersPath
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.Opened

/-! # A size refusal taken as a lost segment that lowers the path limit

IP refused the chosen segment as too large, naming a limit that keeps the
send MSS but lowers the path limit of the connection's log (RFC 1191 section
6.4, RFC 8201 section 5.4). Native `too_large_chosen` runs `limit_segment`
first, which writes the path MSS alone (`limit_segment_kept`), and then takes
the refusal as `unsent_chosen` takes any refusal: the segment counts as lost.

The step is read in that order (owner ruling (a)): the path write on the
chosen row, logging IP's refusal, the reduction and the congestion record
where a congestion state is in force, the segment still chosen
(`path_write_step`); then the plain lost step from that host
(`plain_unsent_core_from_path`), logging the segment as sent
(`unsentSeg … (.tooLarge limit)`). The calls are
`TcpLayerSizeRefusal.sizeCallsLost`. At the lost segment the reduction is
already logged, so the limit lowers no path limit any more: a lawful size
refusal (`PathLimitOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrameHost (SlotStep active_after active_before slot_at recordId_eq other_id_ne
  names_after)
open TcpLayerTopRowsInvPlus (RowsInvPlus TcpTopInvPlus)
open TcpLayerTopTimersRowEmit (prepare_row_origin_spec)
open TcpLayerTopRowPath (cfgPath rowIpVersion rowOptions)
open TcpLayerScoreboard (ok_inj)
open TcpLayerSentFrame (setPath)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A size refusal taken as a lost segment whose limit lowers the path limit
keeps `TcpTopInvPlus`, with events at the call: the path write, then the plain
lost step on the row it leaves. -/
theorem lost_unsent_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (limit : U32) (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row)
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
    (pmVal : pm.val = min row.send_cold.path_mss.val (limit.val - 20))
    (atLeast : 48 ≤ limit.val - 20)
    (sendFits : row.agreed.send_mss.val + rowOptions row ≤ limit.val - 20)
    (lowers : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      fixedHeaderLen + minSendMss ≤ limit.val ∧
        limit.val < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ after : conn.Conn Bf Rn,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (setPath pm row) s'.built s'.clock = ok after ∧
      ∃ es', TcpTopInvPlus mem laws config key cookieKey
          deviceMtu { s' with
            rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
              (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after)),
            turn := turn', prepared := .Nothing }
          (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro r
  have rel' := H'.toRel
  have hci := rel'.clock_inv
  obtain ⟨row0, hslot0, ready0, _, _, _, heff_eq, _⟩ :=
    prepare_row_origin_spec now hd at_ H.toRel prep selected rel'
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  have four : HasFourTuple row.state := ready0.live
  have live : row.state ≠ .Closed := by
    intro closed; rw [closed] at four; exact four
  -- the path write, the segment still chosen
  obtain ⟨current, W, _, _⟩ := path_write_step now hd at_ H prep selected H' limit row hslot back
    backCount backRow cs hR hRowsP hNB hDue init inc hcs_nm pm pmVal atLeast sendFits lowers
  set nm := slotRecordId at_ row
  set t := s'.clock.val
  set L := l ++ es
  set next := TcpLayerSizeRefusal.sizeNext inc t limit.val current
  set esA := pathWrittenCalls nm inc.pair t limit.val current
  set cs2 := Function.update cs nm (init ++ [next])
  -- the plain lost step from the host it leaves
  have C := TcpLayerTopTimersRowEmit.ChosenRow.of_prepare now hd at_ H.toRel prep selected H'.toRel
    row hslot
  obtain ⟨after, tx, more, hsent, htx, downOk, P⟩ :=
    plain_unsent_core_from_path hd at_ (.TooLarge limit) row pm C back backCount backRow turn'
      turnBound init inc next W
  refine ⟨after, hsent, ?_⟩
  set ev : CallsEv Msg := CallsEv.unsentSeg nm next.pair tx more (tcpRefusalOf (.TooLarge limit))
  have hstepA := W.step
  have slotA := slot_at hstepA
  have nmA : slotRecordId at_ (setPath pm row) = nm := recordId_eq hstepA
  have fourA : HasFourTuple (setPath pm row).state := four
  have selectedA : cs2 nm = init ++ [next] := Function.update_self _ _ _
  have lastA : (cs2 nm).getLast? = some next := by rw [selectedA]; simp
  have namedA : nm ∈ names (toHostLog (L ++ esA)) := W.matched.in_names
  -- at the lost segment the reduction is logged: the limit lowers no path limit
  have versionRead : pairVersion inc.pair = rowIpVersion row := by
    rw [← hstepA.match0.pair_eq four]
    unfold endsToPair pairVersion rowIpVersion
    cases row.ends.network <;> rfl
  have sized : ∀ cs₀, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (toHostLog (L ++ esA)) cs₀ (tcpCookieTags cookieKey) →
      sizeRefusalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (L ++ esA))
        ev := by
    intro cs₀ hr₀
    show lowersPath (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (L ++ esA))
      nm next.pair limit.val = false
    rw [TcpLayerSizeRefusal.lowersPath_last config.receive_bytes key W.reads hr₀ namedA selectedA
      (W.rows.1.reopen_no_syn_data _ namedA) (W.rows.1.listen_start_clean _ namedA)
      (W.inv.open_first _) W.matched.not_ended
      (TcpLayerSizeRefusal.opened_of_matched W.reads lastA W.matched fourA) limit.val]
    apply decide_eq_false
    rintro ⟨_, below⟩
    have before := (lowers config.receive_bytes key).2
    rw [← versionRead] at before
    change limit.val < cfgPath deviceMtu config.receive_bytes key (pairVersion inc.pair)
      next.proto at below
    rw [TcpLayerSizeRefusal.sizeNext_proto,
      show inc.proto ++ [Event.pathMtuReduced t limit.val] =
        proj (entries inc.log ++ [.wire (.pathMtuReduced t limit.val)]) from
        (TcpLayerSizeRefusal.proj_snoc_size _ t limit.val).symm,
      TcpLayerSizeRefusal.cfgPath_after_reduced _ _ _ _ t limit.val before] at below
    omega
  -- the clock
  have hclk_form : r.clock L now = t :=
    (TcpLayerTopTimersReset.effNow_eq_clock now hci).symm.trans (congrArg UScalar.val heff_eq)
  have hclkA : r.clock (L ++ esA) now = t :=
    (TcpLayerTopTimersReset.effNow_eq_clock now W.inv.toRel.clock_inv).symm.trans
      (congrArg UScalar.val heff_eq)
  obtain ⟨keptB, nwB, nrcB, ofB, _, onB⟩ :=
    plain_out_calls now hd (.TooLarge limit) W.inv nmA W.reads W.rows.1 P htx (le_refl _) downOk
      sized hclkA
  have hPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { s' with
        rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
          (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after)),
        turn := turn', prepared := .Nothing }
      ((L ++ esA) ++ [ev]) (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) :=
    ⟨keptB, P.clock, P.queue, ⟨_, P.reads, ⟨P.rows, P.records⟩, P.notBefore, P.due⟩, nwB, nrcB, ofB⟩
  -- the path write is on time
  have ownsA : ActiveRowOwns deviceMtu mem laws { s' with rows := back (some (setPath pm row)) }
      (L ++ esA) nm next :=
    ⟨at_, setPath pm row, slotA, live, nmA, by rw [← nmA]; exact W.matched⟩
  have nextProto : next.proto = inc.proto ++ [.pathMtuReduced t limit.val] :=
    TcpLayerSizeRefusal.sizeNext_proto inc t limit.val current
  have onA : OnTime r L esA t t := by
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step_path hci hR hRowsP.1
      W.inv.toRel.clock_inv W.inv.toRel.host_queue W.reads W.rows.1 (le_refl t) (le_refl t)
      (active_before hstepA live) hstepA.cs_nm hstepA.cs'_nm hstepA.cs'_other
      (fun n named => (names_after hstepA n).mp named) hstepA.agreed_eq ?_
      (Or.inl ⟨⟨[.pathMtuReduced t limit.val], nextProto,
        (fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc),
        (fun e he => by obtain rfl := List.mem_singleton.mp he; rfl)⟩, ownsA⟩)
      (pathWrittenCalls_not_unmatched nm inc.pair t limit.val current)
      (fun old => pathLimitOk_append old (pathWrittenCalls_quiet nm inc.pair t limit.val current))
    intro j r0 cur hact
    rcases active_after hstepA hRowsP.1 j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨[.pathMtuReduced t limit.val], nextProto,
        fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc⟩,
        recordId_eq hstepA⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  -- the whole step
  have evTimes : ∀ e ∈ esA ++ [ev], e.time = some t := by
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact pathWrittenCalls_time nm inc.pair t limit.val current e old
    · obtain rfl := List.mem_singleton.mp new
      exact congrArg some htx
  refine ⟨esA ++ [ev], by simpa only [List.append_assoc] using hPlus, ?_, ?_⟩
  · rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ evTimes
  · rw [hclk_form]
    intro recoverable
    have afterA := onA recoverable
    rw [← hclkA] at afterA
    have afterB := onB afterA
    rw [hclkA, List.append_assoc] at afterB
    exact afterB

end TcpLayerTopAssemblyDischarges
