import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.ProgramOfTcpTable
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.TcpRunsKept
import TcpLayer.Top.Calls.HostAnswers

/-! # The ledger over a run of host calls on the TCP table

What the step laws of the TCP calls share: the frame of `ProgramOf` for a call that leaves UDP alone, the
places of the table over a run of host calls, the entry of a row a call did not touch, and the table after
an OPEN on a handle the program holds. Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The clause `shown` of `ProgramOf`: what was shown and not taken is what a RECEIVE may give. -/
def ShownReceivable (o : Offsets) (s : Settings) (g : Program) (r : Records) : Prop :=
  ∀ h, g.shown h ≠ [] → ∃ nm, g.nm h = some nm ∧ Receivable o s r nm (g.shown h)

/-- Frame `ProgramOf` across a TCP call that leaves UDP's table and UDP's records untouched. -/
theorem ProgramOf.frame_tcp_records {o : Offsets} {s : Settings} {state state' : p.State}
    {g g' : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (udp : state'.sockets.udp = state.sockets.udp)
    (udpRun : r'.udpRun = r.udpRun) (udpLog : r'.udpLog = r.udpLog) (ended : r'.ended = r.ended)
    (same : Program.SameUdp g g') (table : TcpTableOf o s state'.sockets g' r')
    (limit : g'.limit = state'.ifaceState.stack.link.receive_limit)
    (anyIp : g'.anyIp = state'.ifaceState.stack.ip.host.config.any_ip)
    (now : ∃ clock, iface.InterfaceOf.impl.now state'.ifaceState = ok clock ∧ g'.now = clock.micros.val)
    (addrs : ∃ addressing, iface.InterfaceOf.addressing state'.ifaceState = ok addressing ∧
      g'.addrs = heldBy addressing)
    (given : GivenOf state'.ifaceState g')
    (tcpNow : g'.tcpNow = state'.sockets.tcp.now.val)
    (settled : ∀ polled, g'.settledAt = some polled →
      polled = state'.ifaceState.now.micros.val ∧
      ∀ wake, PublicWakeSelected p.tcp p.udp state'.ifaceState state'.sockets wake →
        state'.ifaceState.stack.last_now.val < wake.val) :
    ProgramOf o s state' g' r' where
  tcps := table.tcps
  tcpOnce := table.tcpOnce
  unheld := table.unheld
  tcpPlaces := table.tcpPlaces
  tcp := table.tcp
  leaving := table.leaving
  tcpRows := table.tcpRows
  over := table.over
  shown := table.shown
  runs := table.runs
  udps := by
    intro h
    rw [same.udps, before.udps h]
    exact exists_congr fun e => by simp only [UdpNamed, UdpEntryAt, udp]
  udpOnce := by rw [same.udps]; exact before.udpOnce
  udp := by
    intro h e named
    have named' : UdpNamed state.sockets h e := by simpa only [UdpNamed, UdpEntryAt, udp] using named
    have old := before.udp h e named'
    exact
      { named := old.named
        options := by rw [same.udpOptions]; exact old.options
        error := by rw [same.udpError]; exact old.error
        slot := by rw [same.port]; exact old.slot
        placed := by rw [same.draft]; exact old.placed
        draft := by rw [same.draft]; exact old.draft }
  udpRows := by
    intro row e at'
    rw [same.udpRows]
    exact before.udpRows row e (by simpa only [UdpEntryAt, udp] using at')
  udpWaits := by
    intro row e slot at'
    have hW := before.udpWaits row e slot (by simpa only [UdpEntryAt, udp] using at')
    simpa [waiting, udpLog, ended] using hW
  bound := by rw [same.udps, same.port, same.bound, udpLog]; exact before.bound
  unbound := by rw [same.port, same.bound]; exact before.unbound
  permitted := by rw [same.udps, same.permitted, udpLog]; exact before.permitted
  next := by
    intro h octets from_ hNext
    rw [same.next] at hNext
    obtain ⟨slot, port, hPort, hRecv⟩ := before.next h octets from_ hNext
    refine ⟨slot, port, by rw [same.port]; exact hPort, ?_⟩
    simpa [ReceivableDatagram, udpRun, udpLog] using hRecv
  drafted := by rw [same.drafted, ended]; exact before.drafted
  limit := limit
  anyIp := anyIp
  now := now
  addrs := addrs
  given := given
  tcpNow := tcpNow
  settled := settled

/-- Extract the host-call step from `PublicCall.Saw` for any call on the TCP table. -/
theorem saw_tcp_step {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} {calls0 : List (TcpSettleCall × TcpSettleAnswer)}
    (saw : call.Saw m next seen) (has : call.TcpCallsOf calls0) :
    ∃ calls steps, call.TcpCallsOf calls ∧ (calls = [] → steps = []) ∧
      next = m.tcpRan steps calls ∧ seen = tcpRanSeen steps calls := by
  rcases saw.cases has.no_poll with ⟨_, _, noTcp, _, _⟩ | hTcp | ⟨_, hUdp, _, _⟩ | hSet | hMade
  · exact (noTcp calls0 has).elim
  · exact hTcp
  · exact (has.not_udp m _ hUdp).elim
  · exact (hSet.no_tcp calls0 has).elim
  · exact (has.not_made hMade).elim

/-- Host calls whose row-count invariance is proved in `TcpTop`. -/
def KeepCountCall : TcpSettleCall → Prop
  | .inl (.OpenPassive .., _) | .inl (.OpenActive .., _) | .inl (.Set .., _)
  | .inl (.Abort .., _) | .inl (.Release .., _) | .inr (.inl _) | .inr (.inr ()) => True
  | _ => False

/-- A `TcpHostRan` sequence of `KeepCountCall`s preserves `Rows.count`. -/
theorem tcpHostRan_keeps_count {TM B G C O : Type}
    {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {mtu : U32} {opens : Usize → Prop} {timed : Bool} {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws mtu opens timed now host calls last)
    (hCalls : ∀ c ∈ calls, KeepCountCall c.1) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count last.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows := by
  induction ran with
  | nil _ => rfl
  | @call h0 h1 h2 q ans more _ _ hRun _ ih =>
    have hHead : KeepCountCall q := hCalls (q, ans) (List.mem_cons_self ..)
    have hTail : ∀ c ∈ more, KeepCountCall c.1 := fun c hc => hCalls c (List.mem_cons_of_mem _ hc)
    have hStep : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count h1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count h0.rows := by
      cases q with
      | inl qa =>
        obtain ⟨hc, data⟩ := qa
        cases hc with
        | OpenPassive row port bound =>
          unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at hRun
          simp only at hRun
          obtain ⟨⟨a0, s0⟩, hCall, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact TcpTop.host_call_open_passive_keeps_count laws hCall
        | OpenActive row la lp ra rp =>
          unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at hRun
          simp only at hRun
          obtain ⟨⟨a0, s0⟩, hCall, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact TcpTop.host_call_open_active_keeps_count laws hCall
        | Set nm setting =>
          unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at hRun
          simp only at hRun
          obtain ⟨⟨a0, s0⟩, hCall, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact TcpTop.host_call_set_keeps_count laws hCall
        | Abort nm =>
          unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at hRun
          simp only at hRun
          obtain ⟨⟨a0, s0⟩, hCall, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact TcpTop.host_call_abort_keeps_count laws hCall
        | Release nm =>
          unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at hRun
          simp only at hRun
          obtain ⟨⟨a0, s0⟩, hCall, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact TcpTop.host_call_release_keeps_count laws hCall
        | _ => exact hHead.elim
      | inr q' =>
        cases q' with
        | inl at_ =>
          unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at hRun
          simp only at hRun
          obtain ⟨⟨_, _⟩, hSet, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact (TcpTop.settle_keeps_count laws hSet).1
        | inr u =>
          cases u
          unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at hRun
          simp only at hRun
          obtain ⟨⟨_, _⟩, hPull, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact (TcpTop.pull_report_at_keeps_count laws hPull).1
    exact (ih hTail).trans hStep
  | rows same _ ih => exact (ih hCalls).trans same.count
  | room held _ ih => exact (ih hCalls).trans held.count
  | sent => exact (hCalls _ (List.mem_cons_self ..)).elim
  | received => exact (hCalls _ (List.mem_cons_self ..)).elim

/-- Preserve `TcpPlaces` across a `TcpTableRanCalls` sequence of `KeepCountCall`s and an equal-length
entries slice. -/
theorem tcpPlaces_of_ran {s : Settings} {before after : p.TcpTable} {mtu : U32} {opens : Usize → Prop} {timed : Bool}
    {calls : List (TcpSettleCall × TcpSettleAnswer)} {es es' : Slice sockets.TcpEntry}
    (places : TcpPlaces s before)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer mtu opens timed before calls after)
    (hCalls : ∀ c ∈ calls, KeepCountCall c.1)
    (hRef : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok es)
    (hRef' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok es')
    (hLen : es'.length = es.length) :
    TcpPlaces s after := by
  obtain ⟨⟨n, hRows, hCount⟩, ⟨es0, hRef0, hLen0⟩, hSmall⟩ := places
  obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
  have hCountEq := tcpHostRan_keeps_count ran.ran hCalls
  have hRows' : sockets.tcp.TcpSockets.rows p.tcp after = ok n := by
    unfold sockets.tcp.TcpSockets.rows at hRows ⊢
    unfold fictionet_layer_tcp.Tcp.memory at hRows ⊢
    simp only [lift, Std.bind_ok] at hRows ⊢
    exact hCountEq.trans hRows
  exact ⟨⟨n, hRows', hCount⟩, ⟨es', hRef', hLen.trans hLen0⟩, hSmall⟩

theorem handle_slot_eq {row : U32} {slot : Usize} (h : slot.val = row.val) :
    UScalar.cast .Usize row = slot := by
  apply UScalar.eq_of_val_eq
  have hb := row.hBounds
  have : (UScalar.cast .Usize row : Usize).val = row.val := by
    simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
  exact this.trans h.symm

/-- Reports in `calls` preserve `TcpSocketOf` on any untouched row `h` whose entry becomes
`tcpEntryAfterCalls slot e calls`. -/
theorem tcpSocketOf_after_reports {o : Offsets} {s : Settings} {before after : p.Sockets}
    {g g' : Program} {r more : Records} {h : sockets.TcpHandle} {e : sockets.TcpEntry}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (was : TcpSocketOf before g h e)
    (hEpoch : after.tcp.epoch = before.tcp.epoch)
    (hEvents : more.tcpEvents = tcpHostEvents calls)
    (hNm : g'.nm h = g.nm h) (hLis : g'.listens h = g.listens h)
    (hOpts : g'.options h = g.options h) (hRoom : g'.room h = g.room h)
    (hIcmp : g'.icmp h = ((g.nm h).bind fun nm => ((reportsOn nm more.tcpEvents).filterMap icmpOf).getLast?).orElse
      fun _ => g.icmp h)
    (hAb : g'.abandoned h = g.abandoned h +
      ((g.nm h).elim 0 fun nm => ((reportsOn nm more.tcpEvents).map abandonedOf).sum)) :
    TcpSocketOf after g' h (tcpEntryAfterCalls (UScalar.cast .Usize h.row) e calls) := by
  have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize h.row) e calls
  have hRep := tcpEntryAfterCalls_reports (UScalar.cast .Usize h.row) e calls
  refine
    { named := hK.1.trans was.named
      nm := by rw [hNm, hK.2.2.2.1]; exact was.nm
      listens := by rw [hLis, hK.2.2.2.2.1]; exact was.listens
      icmp := ?_
      abandoned := ?_
      options := by rw [hOpts, hK.2.2.2.2.2.1]; exact was.options
      room := by rw [hRoom, hK.2.2.2.2.2.2.2, hK.2.2.2.2.2.2.1, hEpoch]; exact was.room }
  · cases hEo : e.opened with
    | none =>
      have hGnm : g.nm h = none := by rw [was.nm, hEo]; rfl
      rw [hIcmp, hGnm]; simp only [Option.bind_none, Option.orElse_none]
      exact (hRep.1 hEo).1.trans was.icmp
    | some gen =>
      have hGnm : g.nm h = some ⟨UScalar.cast .Usize h.row, gen⟩ := by rw [was.nm, hEo]; rfl
      rw [hIcmp, hGnm, hEvents]
      simp only [Option.bind_some]
      rw [(hRep.2 gen hEo).1, was.icmp]
  · cases hEo : e.opened with
    | none =>
      have hGnm : g.nm h = none := by rw [was.nm, hEo]; rfl
      rw [hAb, hGnm]; simp only [Option.elim_none, Nat.add_zero]
      exact (congrArg UScalar.val (hRep.1 hEo).2).trans was.abandoned
    | some gen =>
      have hGnm : g.nm h = some ⟨UScalar.cast .Usize h.row, gen⟩ := by rw [was.nm, hEo]; rfl
      rw [hAb, hGnm, hEvents]
      simp only [Option.elim_some]
      rw [(hRep.2 gen hEo).2, was.abandoned]
      omega

/-- Shared `TcpTableOf` preservation for an open (`listen` or `connect`) on an existing handle `h`
that names `nm` on `slot`, updates row `slot` with `opened := some nm.generation`, `listen := lis`,
`icmp := none`, `abandoned := 0`, `room := 0`, and folds `tcpEntryAfterCalls` on every other row. -/
theorem tcpTableOf_after_open {set set' : p.Sockets} {g g0 g' : Program} {r r' more : Records}
    {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64) {slot : Usize} {nm : TcpName}
    {lis : Option sockets.ListenEndpoint} {es es' : Slice sockets.TcpEntry}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (table : TcpTableOf o s set g r) (places' : TcpPlaces s set'.tcp)
    (hEp : set'.tcp.epoch = set.tcp.epoch)
    (hRead : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es)
    (hRow : sockets.tcp.TcpSockets.row_of p.tcp set.tcp h = ok (.Ok slot))
    (hNmRow : nm.row = slot)
    (hRef' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set'.tcp.entries = ok es')
    (hLen' : es'.length = es.length)
    (hAt' : ∀ e, es[slot]? = some e →
      es'[slot]? = some { e with opened := some nm.generation, listen := lis.getD ⟨none, 0#u16⟩,
        icmp := none, abandoned := 0#u64, room := 0#usize })
    (hOther' : ∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
      es'[j]? = some (tcpEntryAfterCalls j e₀ calls))
    (hMoreEv : more.tcpEvents = tcpHostEvents calls)
    (hNoRepNew : reportsOn nm (tcpHostEvents calls) = [])
    (hG0 : g0.tcps = g.tcps ∧ g0.nm = put g.nm h (some nm) ∧ g0.listens = put g.listens h lis ∧
      g0.room = put g.room h [] ∧ g0.options = g.options ∧ g0.leaving = g.leaving ∧
      g0.tcpRows = g.tcpRows ∧ g0.icmp = put g.icmp h none ∧ g0.abandoned = put g.abandoned h 0)
    (hG' : g'.tcps = g0.tcps ∧ g'.nm = g0.nm ∧ g'.listens = g0.listens ∧ g'.room = g0.room ∧
      g'.options = g0.options ∧ g'.leaving = g0.leaving ∧ g'.tcpRows = g0.tcpRows ∧
      (∀ k, g'.icmp k = ((g0.nm k).bind fun n => ((reportsOn n more.tcpEvents).filterMap icmpOf).getLast?).orElse
        fun _ => g0.icmp k) ∧
      (∀ k, g'.abandoned k = g0.abandoned k +
        ((g0.nm k).elim 0 fun n => ((reportsOn n more.tcpEvents).map abandonedOf).sum)))
    (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (sets : ∀ c ∈ calls, ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = slot)
    (runs : RunsWith (userCalls r'.tcpEvents) nm (g'.options h))
    (over : ∀ k n, g'.over k ≠ none → g'.nm k = some n → ConnectionNow o s r' n fun _ log =>
      ended (proj (entries log)) = true ∨ userEnded log = true)
    (shown : ShownReceivable o s g' r') :
    TcpTableOf o s set' g' r' := by
  obtain ⟨selSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries set.tcp h with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans hRead)
  have hSlotEq : UScalar.cast .Usize h.row = slot := handle_slot_eq selected.row
  have hSameRows : SameTcpRows set set' := by
    constructor
    · rintro row e' ⟨es1, hR1, hAt1⟩
      obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
      have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
        have hb := row.hBounds
        simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
      by_cases hEq : UScalar.cast .Usize row = slot
      · have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [hVal] using hAt1
        cases Option.some.inj ((hAt' entry selected.at_).symm.trans hAt1')
        exact ⟨entry, ⟨es, hRead, by rw [← hVal, hEq]; exact selected.at_⟩, rfl, rfl, rfl⟩
      · have hInB : row.val < es.val.length := by
          have h1 := (List.getElem?_eq_some_iff.mp hAt1).1
          have : es'.val.length = es.val.length := hLen'
          omega
        obtain ⟨e0, hE0⟩ : ∃ e0, es.val[row.val]? = some e0 := ⟨_, List.getElem?_eq_getElem hInB⟩
        have hOth := hOther' (UScalar.cast .Usize row) e0 hEq (by simpa [hVal] using hE0)
        have hAt1' : es'[UScalar.cast .Usize row]? = some e' := by simpa [hVal] using hAt1
        cases Option.some.inj (hOth.symm.trans hAt1')
        have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize row) e0 calls
        exact ⟨e0, ⟨es, hRead, hE0⟩, hK.2.1, hK.1, hK.2.2.1⟩
    · rintro row e ⟨es1, hR1, hAt1⟩
      obtain rfl := Library.ok_inj (hRead.symm.trans hR1)
      have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
        have hb := row.hBounds
        simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
      by_cases hEq : UScalar.cast .Usize row = slot
      · have hAt1' : es[slot]? = some e := by rw [← hEq]; simpa [hVal] using hAt1
        cases Option.some.inj (selected.at_.symm.trans hAt1')
        exact ⟨_, ⟨es', hRef', by rw [← hVal, hEq]; exact hAt' entry selected.at_⟩, rfl, rfl, rfl⟩
      · have hOth := hOther' (UScalar.cast .Usize row) e hEq (by simpa [hVal] using hAt1)
        have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize row) e calls
        exact ⟨tcpEntryAfterCalls (UScalar.cast .Usize row) e calls,
          ⟨es', hRef', by simpa [hVal] using hOth⟩, hK.2.1, hK.1, hK.2.2.1⟩
  have hHeld : h ∈ g.tcps := (table.tcps h).mpr ⟨entry, tcpNamed_of_selected minted selected⟩
  exact
    { tcps := fun k => by
        rw [hG'.1, hG0.1, table.tcps k]
        constructor
        · rintro ⟨e, m1, a1, t1⟩; obtain ⟨e', a', t', -, -⟩ := hSameRows.forth _ e a1; exact ⟨e', m1, a', t'.trans t1⟩
        · rintro ⟨e', m1, a', t1⟩; obtain ⟨e, a1, t', -, -⟩ := hSameRows.back _ e' a'; exact ⟨e, m1, a1, t'.symm.trans t1⟩
      tcpOnce := by rw [hG'.1, hG0.1]; exact table.tcpOnce
      unheld := fun k hNot => by
        rw [hG'.1, hG0.1] at hNot
        have hNe : k ≠ h := fun eq => hNot (eq ▸ hHeld)
        rw [hG'.2.1, hG0.2.1]
        simpa [put, hNe] using table.unheld k hNot
      tcpPlaces := places'
      tcp := by
        rintro k e' ⟨m1, ⟨es1, hR1, hAt1⟩, hTag1⟩
        obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
        have hVal : (UScalar.cast .Usize k.row : Usize).val = k.row.val := by
          have hb := k.row.hBounds
          simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : k.row.val < 2 ^ System.Platform.numBits)]
        by_cases hEq : UScalar.cast .Usize k.row = slot
        · have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [hVal] using hAt1
          cases Option.some.inj ((hAt' entry selected.at_).symm.trans hAt1')
          have hIs : k = h := by
            have ht : k.tag = h.tag := hTag1.symm.trans selected.tag
            have hr : k.row = h.row := UScalar.eq_of_val_eq (by rw [← hVal, hEq]; exact selected.row)
            cases k; cases h; simp_all
          subst hIs
          have was := table.tcp h entry (tcpNamed_of_selected minted selected)
          have hNmEq : ({ row := UScalar.cast .Usize h.row, generation := nm.generation } : TcpName) = nm := by
            cases nm; simp only at hNmRow; rw [hSlotEq, ← hNmRow]
          exact
            { named := was.named
              nm := by rw [hG'.2.1, hG0.2.1]; simp [put, hNmEq]
              listens := by rw [hG'.2.2.1, hG0.2.2.1]; simp [put]
              icmp := by
                rw [hG'.2.2.2.2.2.2.2.1 h, hG0.2.1, hG0.2.2.2.2.2.2.2.1, hMoreEv]
                simp [put, hNoRepNew]
              abandoned := by
                rw [hG'.2.2.2.2.2.2.2.2 h, hG0.2.1, hG0.2.2.2.2.2.2.2.2, hMoreEv]
                simp [put, hNoRepNew]
              options := by rw [hG'.2.2.2.2.1, hG0.2.2.2.2.1]; exact was.options
              room := by rw [hG'.2.2.2.1, hG0.2.2.2.1]; simp [put] }
        · have hInB : k.row.val < es.val.length := by
            have h1 := (List.getElem?_eq_some_iff.mp hAt1).1
            have : es'.val.length = es.val.length := hLen'
            omega
          obtain ⟨e0, hE0⟩ : ∃ e0, es.val[k.row.val]? = some e0 := ⟨_, List.getElem?_eq_getElem hInB⟩
          have hOth := hOther' (UScalar.cast .Usize k.row) e0 hEq (by simpa [hVal] using hE0)
          have hAt1' : es'[UScalar.cast .Usize k.row]? = some e' := by simpa [hVal] using hAt1
          cases Option.some.inj (hOth.symm.trans hAt1')
          have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize k.row) e0 calls
          have hNe : k ≠ h := by rintro rfl; exact hEq hSlotEq
          have was := table.tcp k e0 ⟨m1, ⟨es, hRead, hE0⟩, hK.2.1.symm.trans hTag1⟩
          exact tcpSocketOf_after_reports (before := set) (after := set')
            (g := g0) (g' := g') (r := r) (more := more) (h := k) (e := e0) (calls := calls)
            ⟨was.named, by rw [hG0.2.1]; simpa [put, hNe] using was.nm,
              by rw [hG0.2.2.1]; simpa [put, hNe] using was.listens,
              by rw [hG0.2.2.2.2.2.2.2.1]; simpa [put, hNe] using was.icmp,
              by rw [hG0.2.2.2.2.2.2.2.2]; simpa [put, hNe] using was.abandoned,
              by rw [hG0.2.2.2.2.1]; exact was.options,
              by rw [hG0.2.2.2.1]; simpa [put, hNe] using was.room⟩
            hEp hMoreEv hG'.2.1 hG'.2.2.1 hG'.2.2.2.2.1 hG'.2.2.2.1
            (hG'.2.2.2.2.2.2.2.1 k) (hG'.2.2.2.2.2.2.2.2 k)
      leaving := fun row e' at' => by
        obtain ⟨e, a1, -, st', -⟩ := hSameRows.back row e' at'
        rw [hG'.2.2.2.2.2.1, hG0.2.2.2.2.2.1, st']
        exact table.leaving row e a1
      tcpRows := fun row e' at' => by
        obtain ⟨e, a1, -, -, gen'⟩ := hSameRows.back row e' at'
        rw [hG'.2.2.2.2.2.2.1, hG0.2.2.2.2.2.1, gen']
        exact table.tcpRows row e a1
      over := over
      shown := shown
      runs := table.runs_after ((table.tcps h).mpr ⟨entry, tcpNamed_of_selected minted selected⟩) events
        (fun c mem n setting data is => (sets c mem n setting data is).trans hSlotEq.symm)
        (fun k ne => by simp [hG'.2.1, hG0.2.1, hG'.2.2.2.2.1, hG0.2.2.2.2.1, put, ne])
        (fun n has => by
          rw [hG'.2.1, hG0.2.1] at has
          obtain rfl : nm = n := by simpa [put] using has
          exact runs) }

#print axioms tcpHostRan_keeps_count
#print axioms tcpTableOf_after_open

end StackAccept
