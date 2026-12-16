import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupSizes
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheck
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftCalls
import StackProofs.Top.Glue.PollUdpColdWildcardManySync

/-! # Native `sync_sockets_slow` on the history of every public SEND

From any entries, lookups and owed report, and any number of rows in use:
- the pulls before the size change hand up the report owed and every entry whose
  lookup had failed;
- the new limits are written, and every first entry that does not fit goes;
- every source left is checked and the deferral marks are cleared. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Waits

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A row that lost an entry waits for nothing, and any other is the same row. -/
private theorem drops_waits {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked} {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') {i : Usize} {sock : Socket U P}
    (read : (uRowsWs mem).row rows i = ok (some sock)) :
    ∃ sock', (uRowsWs mem).row rows' i = ok (some sock') ∧
      sock'.wait_v6 = if coldWildcardGone drops i = 0 then sock.wait_v6 else .None := by
  induction gone generalizing sock with
  | nil => exact ⟨sock, read, rfl⟩
  | @cons _ _ _ _ _ _ d rest first _ ih =>
    by_cases here : d.slot = i
    · subst here
      obtain ⟨_, _, _, _, _, _, after, _⟩ := first.head
      obtain ⟨sock', there, wait⟩ := ih after
      refine ⟨sock', there, ?_⟩
      have some_ : coldWildcardGone (d :: rest) d.slot ≠ 0 := by
        unfold coldWildcardGone; rw [coldWildcardDropsAt_cons, ite_eq_left rfl]; simp
      rw [ite_eq_right some_, wait]
      split <;> rfl
    · obtain ⟨sock', there, wait⟩ := ih ((first.other i (Ne.symm here)).trans read)
      refine ⟨sock', there, ?_⟩
      rw [wait]
      unfold coldWildcardGone
      rw [coldWildcardDropsAt_cons, ite_eq_right here]

end Waits

/-- The check writes the same phase whether or not a source was chosen. -/
theorem PublicSourceEntry.settled_rechecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (e : PublicSourceEntry) : (e.rechecked s4 s6 a).settled = e.rechecked s4 s6 a := by
  cases e with
  | named _ | bootstrap _ => rfl
  | late occ _ =>
    cases occ with
    | named _ | bootstrap _ => rfl
    | wildcard _ =>
      unfold PublicSourceEntry.rechecked PublicSourceOccurrence.lateRechecked ColdWildcardTracked.rechecked
      dsimp only [PublicSourceEntry.settled]
      split <;> rfl
  | wildcard t =>
    change PublicSourceEntry.wildcard (t.rechecked s4 s6).settled = .wildcard (t.rechecked s4 s6)
    unfold ColdWildcardTracked.rechecked ColdWildcardTracked.settled
    split <;> rfl

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem publicSource_sync_sockets_slow_on_rows {history : PublicSourceHistory}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets}
    (storage : UdpStorageLaws (udpMemOf udp)) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) (sources : StackUdpSourcesValid s.stack)
    (initial : history.OnRows udp c₀ facts₀ n ss)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ pre post esPre esPost oldAddrs,
      PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have reads := addresses ss.udp.udp.addresses s.stack.addresses addrs' steps.setAddresses
  have pair := steps.unblocked s.stack.turn initControl.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨released, unblocked, pair⟩ := Library.bind_ok_inv pair
  obtain rfl : released = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  let live := udpSyncLive s.stack
  let owedLog : PublicUdpLog := match ss.udp.udp.send_error with
    | none => []
    | some why => publicSourceHandedLog (history.refusal.map Prod.fst) why (udpSlotReport ss.udp.udp why)
  -- The report owed on entry, and the sources written before the first pull.
  obtain ⟨esOwed, q₀, st₀, live₀, quiet₀⟩ : ∃ es q₀, PublicSourceDraining (udpMemOf udp) c₀ facts₀ n
      ss.udp.udp.source4 ss.udp.udp.source6 ss.udp.udp.addresses
      { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
      (history.ordinary ++ es) (history.log.model ++ owedLog.model) q₀ tagged history.entries history.lookups ∧
      q₀.live = q.live ∧ (ss.udp.udp.send_error = none ∨ history.refusal.isSome → es = []) := by
    cases owed : ss.udp.udp.send_error with
    | none =>
      have out := (st.draining.1 owed).2
      refine ⟨[], q, ?_, rfl, fun _ => rfl⟩
      rw [show owedLog = [] by simp only [owedLog, owed], show PublicUdpLog.model [] = [] from rfl, List.append_nil,
        List.append_nil]
      exact ⟨out.base, out.body, out.checks⟩
    | some why =>
      obtain ⟨row, _, q₀, out, same_⟩ := st.draining.2 why owed
      refine ⟨publicSourceDeliverEvents history.refusal why, q₀, ?_, same_, fun none_ => ?_⟩
      · rw [show owedLog = publicSourceHandedLog (history.refusal.map Prod.fst) why
            (.IpResult (some ss.udp.udp.send_error_at) (.Refused why)) by
          simp only [owedLog, owed]; unfold udpSlotReport; rw [ite_eq_right row]]
        exact ⟨out.base, out.body, out.checks⟩
      · have some_ := none_.resolve_left (by simp)
        unfold publicSourceDeliverEvents
        cases eq : history.refusal with
        | none => rw [eq] at some_; cases some_
        | some _ => rfl
  have atRow : ss.udp.udp.send_error = none ∨ ss.udp.udp.send_error_at ≠ UNFIT := st.notUnfit
  -- The pulls before the size change.
  obtain ⟨pre, entries₁, lookups₁, esPre, q₁, tagged₁, drain₁, reports₁, st₁, live₁, quiet₁, _⟩ :=
    st₀.drain laws sendFacts steps.preDrain (live := udpCheckedLive ss.udp.udp live.addrs) rfl rfl fun _ => 0
  have preLookup := drain₁.all_lookup atRow
  have clean₁ : NoFailedLookupBelow (udpMemOf udp) uPre.rows n.val := drain₁.noneFailed st.none_failed
  have frame₁ := drain₁.frame
  have left₁ := drain₁.left
  -- The limits, and what the same call took.
  let sized : Udp UM U P Rows Addr := { uPre with size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 }
  have stSized := st₁.with_sizes s.stack.sizes.1 s.stack.sizes.2
  have drop : Udp.drop_unfit (udpMemOf udp) sized = ok uSized := by
    have native := steps.setSizes
    unfold Udp.set_sizes at native
    have same_ : sized = { uPre with
        size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2, send_error := none } := by
      rw [← steps.preDrainEmpty]
    rw [same_]
    simpa [steps.preDrainEmpty] using native
  obtain ⟨first, entries₂, lookups₂, scan, causes₂, unfit₂, fit₂⟩ : ∃ first entries₂ lookups₂,
      PublicSourceScan (udpMemOf udp) n True sized uSized (publicSourceGone pre) entries₁ lookups₁ first entries₂
        lookups₂ ∧
      (∀ d ∈ first, d.cause = .size live (udpSlotLimit (live.z4, live.z6) d.entry.remote)) ∧
      (uSized.send_error ≠ none → uSized.send_error_at = UNFIT) ∧
      (uSized.send_error = none →
        AllFrontsFitBelow (udpMemOf udp) uSized.rows uSized.size4_max uSized.size6_max n) := by
    rcases stSized.scan_unfit laws (sized := True) trivial (show sized.send_error = none from steps.preDrainEmpty)
      (live := live) rfl rfl drop (publicSourceGone pre) with ⟨same_, fit⟩ | ⟨d, scan, cause, full⟩
    · refine ⟨[], _, _, .nothing steps.preDrainEmpty clean₁ (fun _ => fit) same_, (fun _ no => nomatch no),
        fun some_ => ?_, fun _ => by rw [same_]; exact fit⟩
      rw [same_] at some_; exact (some_ steps.preDrainEmpty).elim
    · refine ⟨[d], _, _, scan, fun e he => by rw [List.mem_singleton.mp he]; exact cause, fun _ => ?_,
        fun none_ => (full none_).elim⟩
      cases scan with
      | took _ _ _ _ frame => rw [frame]; change d.owedAt = UNFIT; unfold PublicSourceDrop.owedAt; rw [cause]
  obtain ⟨esFirst, q₂, tagged₂, st₂, live₂, quiet₂⟩ := stSized.scanned sendFacts scan
  have frame₂ : uSized = { uPre with
      rows := uSized.rows, size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2
      send_error := uSized.send_error, send_error_at := uSized.send_error_at } := scan.frame
  have clean₂ := scan.noneFailed (k := n.val) clean₁
  -- The pulls after it.
  obtain ⟨later, entries₃, lookups₃, esLater, q₃, tagged₃, drain₃, reports₃, st₃, live₃, quiet₃, causes₃⟩ :=
    st₂.drain laws sendFacts steps.postDrain (live := live) (by rw [frame₂]; rfl) (by rw [frame₂]; rfl)
      (publicSourceGone (pre ++ first))
  have clean₃ := drain₃.noneFailed fun _ => clean₂
  have allSize := drain₃.all_size clean₂
  have frame₃ := drain₃.frame
  have left₂ := scan.left
  have left₃ := drain₃.left
  have fit₃ : AllFrontsFitBelow (udpMemOf udp) uDrained.rows s.stack.sizes.1 s.stack.sizes.2 n := by
    have fit := drain₃.all_fit clean₂ unfit₂ fit₂
    rw [frame₂] at fit; exact fit
  have total : ∀ i, publicSourceGone pre i + publicSourceGone (first ++ later) i =
      publicSourceGone (pre ++ (first ++ later)) i := fun i => (publicSourceGone_append ..).symm
  have entriesEq : entries₃ = publicSourceAfterDrops (publicSourceGone (pre ++ (first ++ later))) history.entries := by
    rw [left₃.1, left₂.1, left₁.1, publicSourceAfterDrops_add, publicSourceAfterDrops_add]
    refine congrArg (publicSourceAfterDrops · _) (funext fun i => ?_)
    rw [publicSourceGone_append, publicSourceGone_append]
  have lookupsEq : lookups₃ = history.lookups.left (publicSourceGone (pre ++ (first ++ later))) := by
    rw [left₃.2, left₂.2, left₁.2, publicSourceLookups_left_add, publicSourceLookups_left_add]
    refine congrArg (ColdWildcardLookups.left _) (funext fun i => ?_)
    rw [publicSourceGone_append, publicSourceGone_append]
  -- What the drains left, and the configuration the check installs.
  have source4 : uDrained.source4 = s.stack.sources.1 := by rw [frame₃, frame₂]; rw [frame₁]
  have addrs : uDrained.addresses = addrs' := by rw [frame₃, frame₂]; rw [frame₁]
  have installed : uDrained = { ss.udp.udp with
      rows := uDrained.rows, source4 := uDrained.source4, source6 := live.s6
      addresses := uDrained.addresses, size4_max := live.z4, size6_max := live.z6
      send_error := none, send_error_at := uDrained.send_error_at } := by
    rw [source4, addrs]
    rw [frame₁] at frame₂
    rw [frame₂] at frame₃
    exact frame₃
  have checkedLive : udpCheckedLive uDrained live.addrs = live := by
    unfold udpCheckedLive
    rw [source4, installed]; rfl
  have drainedReads : UdpEffect.ReadsAs (udpMemOf udp).AddressListInst uDrained.addresses live.addrs := by
    rw [addrs]; exact reads
  have liveEq : q₃.live = some (publicSourceSized (cfgWithLive c₀ q.live) s.stack.sizes.1 s.stack.sizes.2) := by
    rw [live₃, live₂]
    change some (publicSourceSized (cfgWithLive c₀ q₁.live) _ _) = _
    rw [live₁, live₀]
  have installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive uDrained live.addrs))) := by
    rw [checkedLive]
    have target := sources.targetCfgOk st.body.config.cfg_ok.min_receive_buffer
    unfold nativeUdpSourceTarget at target
    cases eq : q.live <;> rw [eq] at target <;> exact { target with }
  -- The source check, then `unblocked`.
  have sound₃ := st₃.sound clean₃
  have before : PublicSourceState (udpMemOf udp) c₀ facts₀ n
      { uDrained with source4 := ss.udp.udp.source4, source6 := ss.udp.udp.source6, addresses := ss.udp.udp.addresses }
      (history.ordinary ++ esOwed ++ esPre ++ [.configured (.configure
        (publicSourceSized (cfgWithLive c₀ q₁.live) s.stack.sizes.1 s.stack.sizes.2))] ++ esFirst ++ esLater)
      (history.log.model ++ owedLog.model ++ PublicUdpLog.model (pre.flatMap (·.log)) ++
        PublicUdpLog.model (first.flatMap (·.log)) ++ PublicUdpLog.model (later.flatMap (·.log)))
      q₃ tagged₃ entries₃ lookups₃ none := by
    refine ⟨st₃.base.run, st₃.base.kept, .inl steps.postDrainEmpty, ?_, fun _ => sound₃.1, fun _ => sound₃.2,
      st₃.checks⟩
    have body := st₃.body
    have same_ : ({ uDrained with send_error := none } : Udp UM U P Rows Addr) = uDrained := by
      rw [← steps.postDrainEmpty]
    change PublicSourceBody _ _ { ({ uDrained with send_error := none } : Udp UM U P Rows Addr) with
      source4 := ss.udp.udp.source4, source6 := ss.udp.udp.source6, addresses := ss.udp.udp.addresses } _ _ _ _ _ _ _
      at body
    rw [same_] at body
    exact body
  have checkedTable := udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows drainedReads
    steps.checkSources
  have checkedState := before.check_sources storage drainedReads installedOk steps.checkSources
  rw [checkedLive] at checkedState
  have physical : UdpSyncedTable (udpMemOf udp) live ((pre ++ (first ++ later)).map (·.plain)) ss.udp.udp
      ss'.udp.udp := by
    have drained₂ : ColdWildcardDrops (udpMemOf udp) uSized.size4_max uSized.size6_max uPre.rows []
        ((first ++ later).map (·.plain)) uDrained.rows [] := by
      have one := scan.native
      rw [show sized.size4_max = uSized.size4_max by rw [frame₂], show sized.size6_max = uSized.size6_max by
        rw [frame₂]] at one
      rw [List.map_append]
      exact one.append drain₃.native
    have drained₁ : ColdWildcardDrops (udpMemOf udp) ss.udp.udp.size4_max ss.udp.udp.size6_max ss.udp.udp.rows []
        (pre.map (·.plain)) uPre.rows [] := drain₁.native
    have done := udpSyncedTable_of_steps drained₁ drained₂ installed (by rw [source4]; rfl) drainedReads
      checkedTable (udp_unblocked_of_run laws (checkedTable.count.trans st₃.body.count) unblocked).1
    rw [← List.map_append] at done
    exact done
  have cleared := (udp_unblocked_of_run laws (checkedTable.count.trans st₃.body.count) unblocked).1
  have config : publicSourceSized (cfgWithLive c₀ q.live) s.stack.sizes.1 s.stack.sizes.2 =
      { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := (cfgWithLive c₀ q.live).addrs
        z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } := by
    unfold publicSourceSized
    rw [st.body.config.source4, st.body.config.source6]; rfl
  have configured : publicSourceSized (cfgWithLive c₀ q₁.live) s.stack.sizes.1 s.stack.sizes.2 =
      { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := (cfgWithLive c₀ q.live).addrs
        z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 } := by rw [live₁, live₀, config]
  have postSize : ∀ d ∈ first ++ later, d.cause = .size live (udpSlotLimit s.stack.sizes d.entry.remote) := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact causes₂ d hd
    · rcases causes₃ d hd with ⟨token, eq⟩ | eq
      · exact (allSize d hd token eq).elim
      · exact eq
  refine ⟨pre, first ++ later, esOwed ++ esPre, esFirst ++ esLater, (cfgWithLive c₀ q.live).addrs,
    { ret := sync_sockets_slow_return run
      stages := ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, first, later, entries₁, entries₂, entries₃, lookups₂,
        ⟨run, steps, reads, reports₁, ?_, unblocked⟩, left₁.2 ▸ drain₁, by rw [frame₁], by rw [frame₁], clean₁,
        left₁.2 ▸ scan, lookupsEq ▸ drain₃, rfl, fit₃, checkedTable, cleared⟩
      preLookup := preLookup
      postSize := postSize
      table := physical
      waits := fun i sock sock' read after => ?_
      oldReads := st.body.config.addresses
      preQuiet := fun none_ all => by rw [quiet₀ none_, quiet₁ all]; rfl
      postQuiet := fun all => by
        rw [quiet₂ fun d hd => all d (List.mem_append_left _ hd),
          quiet₃ fun d hd => all d (List.mem_append_right _ hd)]
        rfl
      at_ := ?_ }⟩
  · rw [List.map_append, ← PublicSourceScan.reports (u := sized) steps.preDrainEmpty scan]; exact reports₃
  · -- The two drains, the check and `unblocked`, row by row.
    obtain ⟨sock₁, read₁, wait₁⟩ := drops_waits drain₁.native read
    obtain ⟨sock₂, read₂, wait₂⟩ := drops_waits scan.native read₁
    obtain ⟨sock₃, read₃, wait₃⟩ := drops_waits drain₃.native read₂
    obtain ⟨sock₄, _, read₄, one⟩ := checkedTable.row i sock₃ read₃
    rw [cleared.row, read₄, Std.bind_ok, Option.map_some] at after
    obtain rfl := Option.some.inj (Library.ok_inj after)
    change sock₄.wait_v6 = _
    rw [show sock₄.wait_v6 = sock₃.wait_v6 by rw [one.fields], wait₃, wait₂, wait₁, publicSourceGone_plain,
      publicSourceGone_plain, publicSourceGone_plain, publicSourceGone_append, publicSourceGone_append]
    by_cases a : publicSourceGone pre i = 0 <;> by_cases b : publicSourceGone first i = 0 <;>
      by_cases c : publicSourceGone later i = 0 <;> simp [a, b, c]
  · have middle : (history.next _ _ _ none _).OnRows udp c₀ facts₀ n
        { ss with udp := { ss.udp with udp := uChecked } } :=
      PublicSourceHistory.recorded_at (udp := udp) (c₀ := c₀) (facts₀ := facts₀) (n := n) (history := history)
        (ordinary := (esOwed ++ esPre) ++ [.configured (.configure
            { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := (cfgWithLive c₀ q.live).addrs
              z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++ (esFirst ++ esLater) ++ [.refresh live])
        (log := publicSourceSyncLog live ss.udp.udp history.refusal pre (first ++ later) history.entries)
        (entries := entries₃.map (·.rechecked live.s4 live.s6 live.addrs)) (lookups := lookups₃)
        (by
          rw [entriesEq, lookupsEq]
          exact (logged.drops _).map _ fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩)
        (by
          have model : (publicSourceSyncLog live ss.udp.udp history.refusal pre (first ++ later)
              history.entries).model = owedLog.model ++ PublicUdpLog.model (pre.flatMap (·.log)) ++
                PublicUdpLog.model (first.flatMap (·.log)) ++ PublicUdpLog.model (later.flatMap (·.log)) := by
            unfold publicSourceSyncLog
            rw [PublicUdpLog.model_append, PublicUdpLog.model_append, PublicUdpLog.model_append,
              publicSourceSyncRechecks_model, List.flatMap_append, PublicUdpLog.model_append]
            simp only [List.append_nil, List.append_assoc]; rfl
          rw [model]
          rw [configured] at checkedState
          simpa only [List.append_assoc] using checkedState)
    rw [entriesEq, lookupsEq] at middle
    exact (publicSource_unblocked_on_rows laws middle unblocked).2

#print axioms publicSource_sync_sockets_slow_on_rows

end StackGlue.Poll
