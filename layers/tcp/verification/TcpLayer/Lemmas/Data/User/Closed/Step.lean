import RfcFormTcpCalls.PathAndReceive
import TcpProtoSpec.SendStream
import TcpLayer.Inv.TopInv.RowClauses.Frame
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.HostReadsSnocConnDataUser
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.User.Closed.Slot
import TcpLayer.Lemmas.Data.User.Closed.Log
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now

/-! # A call of the application on a connection that has ended

`closed_dataUser_step` is `live_dataUser_step_invs` for a CLOSED row: a RECEIVE taken or
refused on it is logged on the record whose connection ended, and the invariant holds after.
The row owns no open connection before or after, so the clauses of the open rows are those
of the other slots, and the record's last log stays ended and owes nothing
(`closedIncOk_snoc_dataUser`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataRfc
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow (rmi_last_of_slot)
open TcpLayerTopDataUserHelpers (slotSome_update_iff)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserClosed

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type}

theorem closed_dataUser_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hclock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hqueue : HostQueueInv mem laws s l)
    (unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (pathOk : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    (now now1 : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (row row' : conn.Conn Bf Rn) {rowNow : U64} {buffer : ring.Ring Bf} {cold : conn.RecvCold}
    {mask : U8} (init : List (Inc Msg)) (last : Inc Msg) (e : Entry Msg)
    (he : IsDataUserEntry e)
    (hnow1 : now1.val = max (callTime now) s.clock.val)
    (ht_e : e.time = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hslot : SlotSome mem s nm.row row)
    (hgen : row.generation = nm.generation)
    (closed : row.state = .Closed)
    (hcs_nm : cs (tcpNameId nm) = init ++ [last])
    (named : tcpNameId nm ∈ names (toHostLog l))
    (notBack : nextStart last.toConn ≠ .listen)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i)
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows nm.row = ok (some row'))
    (shape : row' = closedRead row rowNow buffer cold mask)
    (later : row.now.val ≤ rowNow.val) (inClock : rowNow.val ≤ now1.val)
    (maskSound : ColdMaskSound row')
    (deferred : mask.val &&& conn.COLD_DEFERRED.val =
      row.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (storage : buffer.storage = row.recv_buffer.storage)
    (ring : RingWf (bufLaw laws) buffer)
    (runs : TcpLayerSackInv.RunsInv (runsLaw laws) row.early row.recv.next.val
      (min row.recv.edge.val
        (row.recv.next.val +
          (((bufLaw laws).view buffer.storage).length - buffer.len.val))))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened
        (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
        (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) (cookie := last.own.any Ev.isRebuilt))
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)
    let cs' : Nat → List (Inc Msg) := fun n =>
      if n = tcpNameId nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    r.Allowed (l ++ [ev]) ∧
    ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ [ev]) ∧
    HostQueueInv mem laws s' (l ++ [ev]) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) ∧
    NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
    DueInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
    OnTime r l [ev] t t := by
  intro r t ev cs'
  let hev : HostEv Msg := .conn (tcpNameId nm) ⟨none, none, .entry e⟩
  let last' : Inc Msg := withEntry last e
  have ht_eq : now1.val = t := by rw [hnow1, hclock.clock_eq]; rfl
  have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [hev] := by
    rw [toHostLog_append]; rfl
  have hr_state : row'.state = row.state := by rw [shape]; rfl
  have hr_gen : row'.generation = row.generation := by rw [shape]; rfl
  have hr_timers : row'.timers = row.timers := by rw [shape]; rfl
  have hr_tw_at_far : row'.tw_at_far = row.tw_at_far := by rw [shape]; rfl
  have hr_reset : row'.reset = row.reset := by rw [shape]; rfl
  have hr_reports : row'.reports = row.reports := by rw [shape]; rfl
  have hr_retrans : row'.retrans = row.retrans := by rw [shape]; rfl
  have hr_def : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by rw [shape]; exact deferred
  have closed' : row'.state = .Closed := hr_state.trans closed
  have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId; rw [hgen]
  have hrec_id' : slotRecordId nm.row row' = tcpNameId nm := by
    unfold slotRecordId; rw [hr_gen, hgen]
  have hproto_last' : last'.proto = last.proto := withEntry_proto last he
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [hto_snoc, names_append]
    simp only [hev, names, List.mem_append, List.mem_singleton]
    exact ⟨fun hor => hor.elim id (fun heq => heq ▸ named), Or.inl⟩
  have notOwned : ¬ ActiveRowOwns deviceMtu mem laws s l (tcpNameId nm) last := by
    rintro ⟨i, r0, hs, live, id0, _⟩
    have same : i = nm.row := congrArg fictionet_interface_streams.tcp.TcpName.row
      (tcpNameId_inj (a := { row := i, generation := r0.generation }) id0)
    subst same
    obtain ⟨_, _, _, h1⟩ := hs; obtain ⟨_, _, _, h2⟩ := hslot
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (h1.symm.trans h2))
    exact live closed
  have lastOk := hrows.closed_inc_ended _ named last (by rw [hcs_nm]; simp) notOwned
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [hto_snoc]
    have hlast_inc_ok : last'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
        (hostHandedOff (toHostLog l) cs (tcpNameId nm) last) := by
      obtain ⟨net, hnet, hsh, _⟩ :=
        (hreads.1 (tcpNameId nm) named).2.2.2.2.2.2.2.2 last (by rw [hcs_nm]; simp)
      refine ⟨net, hnet, fun ev0 hev0 => ?_, ?_⟩
      · simp only [last', withEntry, List.mem_append, List.mem_singleton] at hev0
        rcases hev0 with h0 | rfl
        · exact hsh ev0 h0
        · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · show EndpointTraceUntimed _ _ _ _ _ last.agreed
          (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
          (hostStaleOffer (toHostLog l) cs (tcpNameId nm) last)
          (hostHandedOff (toHostLog l) cs (tcpNameId nm) last)
          ((last.own ++ [Ev.entry e]).any Ev.isRebuilt)
        rw [← List.append_assoc, entries_snoc_entry]
        exact (hlast_ok net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
    refine hostReads_snoc_conn_dataUser he hreads named hcs_nm ?_ (fun _ => notBack)
      hlast_inc_ok hrows.handOffs_complete
    intro e0 he0 te hte
    have h1 := hclock.host_time_le e0 he0 te hte
    have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
    rw [h2, hnow1]; omega
  have hnd' : NonDecreasing (l ++ [ev]) := by
    refine nonDecreasing_snoc (t := t) hclock.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte) ?_
    intro te hte
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Option.some.injEq] at hte
    exact hte.symm.trans ht_e
  have hlat' : r.latest (l ++ [ev]) = t :=
    latest_snoc_at (latest_le_clock l now) (by simp only [ev, CallsEv.time, HostEv.time, Ev.time, ht_e]; rfl)
  have hnod_hev : noDeferredReply hev = true := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hqueue.owed_match
  obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hqueue.pending_reports_match
  have hallowed : r.Allowed (l ++ [ev]) :=
    ⟨⟨cs', hreads'⟩, ⟨ost, owedState_snoc_host host hnod_hev⟩,
     ⟨prs, pendingReports_snoc_host hprs⟩, hnd', unmatchedIcmpOk_append unmatched (by simp [ev]),
     TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append pathOk (by simp [ev, CallsEv.sizeQuiet])⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 →
      (i = nm.row ∧ row' = r0) ∨ (i ≠ nm.row ∧ SlotSome mem s i r0) := by
    intro i r0 hs'
    rw [slotSome_update_iff hcnt hother hat] at hs'
    rcases hs' with ⟨rfl, rfl, _⟩ | ⟨hne, hs⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne, hs⟩
  have hslot_at' : SlotSome mem s' nm.row row' := by
    obtain ⟨n, hc, hlt, _⟩ := hslot
    exact ⟨n, by rw [hcnt]; exact hc, hlt, hat⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 →
      (i = nm.row ∧ r0 = row ∧ SlotSome mem s' nm.row row') ∨
      (i ≠ nm.row ∧ SlotSome mem s' i r0) := by
    intro i r0 hs
    by_cases heq : i = nm.row
    · subst heq
      obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
      rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, hslot_at'⟩
    · obtain ⟨n, hc, hlt, hr⟩ := hs
      exact Or.inr ⟨heq, n, by rw [hcnt]; exact hc, hlt, by rw [hother i heq]; exact hr⟩
  have hother_id_ne : ∀ (i : Usize) (r0 : conn.Conn Bf Rn), i ≠ nm.row → slotRecordId i r0 ≠ tcpNameId nm := by
    intro i r0 hne heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) = nm :=
      tcpNameId_inj heq
    exact hne (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  have hmatch_other : ∀ i r0 inc, i ≠ nm.row →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i r0) r0 inc := by
    intro i r0 inc hne hm
    refine { hm with
      in_names := (hnames_eq _).mpr hm.in_names
      listen_sync := fun hst => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hst
        have hsub_eq : subLog (slotRecordId i r0) (toHostLog (l ++ [ev])) = subLog (slotRecordId i r0) (toHostLog l) := by
          rw [hto_snoc, TcpLayerTopRecoverable.subLog_append]
          have hne_id : tcpNameId nm ≠ slotRecordId i r0 := (hother_id_ne i r0 hne).symm
          simp [subLog, hev, hne_id]
        refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
        rw [hto_snoc, awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
          ⟨none, none, .entry e⟩
          (by rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)]
        exact h4
      passive_binding_sync := by
        have hno : (Ev.entry e).isOpen = false := by
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simpa only [hto_snoc, hev,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry e⟩ hno] using hm.passive_binding_sync
      syn_recv_listen_carried := fun hst hop => by
        have hno : (Ev.entry e).isOpen = false := by
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simpa only [hto_snoc, hev,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry e⟩ hno] using hm.syn_recv_listen_carried hst hop }
  have hreop_clean' : ∀ nm' ∈ names (toHostLog (l ++ [ev])), ∀ inc ∈ cs' nm',
      ∀ y m, (inc.start = .reopened ∧
        inc.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm' hnm' inc hinc y m hcar
    have hnm_l := (hnames_eq nm').mp hnm'
    by_cases heq : nm' = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.reopen_no_syn_data _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m hcar
      · exact hrows.reopen_no_syn_data _ hnm_l last (by rw [hcs_nm]; simp) y m hcar
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.reopen_no_syn_data _ hnm_l inc hinc y m hcar
  have hlisten_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])),
      Uniq.AllListenStartClean (cs' n) := by
    intro n hn inc hinc hx
    have hn_old := (hnames_eq n).mp hn
    by_cases heq : n = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.listen_start_clean _ hn_old inc
          (by rw [hcs_nm]; exact List.mem_append_left _ hp) hx
      · have hstart : nextStart last'.toConn = nextStart last.toConn := by
          have hproto : last'.toConn.proto = last.toConn.proto := hproto_last'
          unfold nextStart
          rw [hproto]
        have hprefix := Uniq.startPrefix_proj_protoRel (a₁ := last'.agreed) (a₂ := last.agreed)
          (l₁ := last'.log) (l₂ := last.log) (Or.inl hproto_last')
        rw [hprefix]
        exact hrows.listen_start_clean _ hn_old last (by rw [hcs_nm]; simp) (hstart ▸ hx)
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.listen_start_clean _ hn_old inc hinc hx
  have hact_back : ∀ i r0 inc', ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) i r0 inc' →
      i ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc' := by
    intro i r0 inc' active
    rcases hslot_rel i r0 active.1 with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
    · exact absurd closed' active.2.1
    · have hgl : (cs (slotRecordId i r0)).getLast? = some inc' := by
        have := active.2.2.1
        simpa [cs', hother_id_ne i r0 hne] using this
      exact ⟨hne, hs, active.2.1, hgl, rmi_last_of_slot
        (slotInv_of_invs hclock hqueue hrows hnb hdue hs) active.2.1 hgl⟩
  have clockLe : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hnow1]
    exact Nat.le_max_right _ _
  have hall : ∀ i r0, SlotSome mem s' i r0 →
      SlotInv laws config key cookieKey deviceMtu cs' (l ++ [ev]) s'.clock s'.reports_owed
        s'.advice_owed i r0 := by
    intro i r0 hs'
    rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
    · rw [hrep, hadv, shape]
      exact slotInv_closed_user (slotInv_of_invs hclock hqueue hrows hnb hdue hslot) closed later
        (by rw [hclk]; exact inClock) (shape ▸ maskSound) deferred storage ring runs
    · exact TcpLayerTopTimersTickLogParts.slotInv_append_other_mono (xs := [⟨none, none, .entry e⟩])
        (by rfl) (by
          intro x member
          rw [List.mem_singleton] at member
          subst member
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
        (hother_id_ne i r0 hne) (by simp [cs', hother_id_ne i r0 hne])
        (slotInv_of_invs hclock hqueue hrows hnb hdue hs) clockLe
        (fun h => hrep.trans h) (fun h => hadv.trans h)
  have hclock' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ [ev]) := by
    refine hclock.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
    · clock_rest
      case non_decreasing => exact hnd'
      case clock_eq => rw [hclk, ht_eq, hlat']
      case clock_lt_far => rw [hclk, hnow1]; exact hclock.call_max_lt_far now
      case host_time_le =>
        intro e0 he0 ta hta
        rw [hto_snoc, List.mem_append, List.mem_singleton] at he0
        rcases he0 with he0 | rfl
        · have := hclock.host_time_le e0 he0 ta hta; rw [hclk, hnow1]; omega
        · simp only [hev, HostEv.time, Ev.time, Option.some.injEq] at hta
          have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
          rw [← hta, h2, hclk]
      case row_now_le => exact fun j r hs => (hall j r hs).row_now_le
      case row_ecn_hold_clock => exact fun j r hs => (hall j r hs).row_ecn_hold_clock
      case row_fresh_isn => exact fun j r hs => (hall j r hs).row_fresh_isn
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) := by
    refine ⟨⟨ost, owedState_snoc_host host hnod_hev, by rw [hlen]; exact hlen_o,
        by rw [howed, hlen, hstart]; exact hrep_o, hnod_o, ?_, ?_⟩,
      ?_, ?_, ?_, by rw [hdm, hlen]; exact hqueue.deferred_owed_imp,
      by rw [hdm]; exact hqueue.deferred_mask_bits,
      fun h0 => by rw [hda]; exact hqueue.deferred_at_far (hdm ▸ h0),
      ?_, ?_, ⟨prs, pendingReports_snoc_host hprs, hnod_p, ?_, ?_⟩⟩
    · intro nm' entry hmem
      obtain ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hnm, hrst, hmat⟩ := hab_l nm' entry hmem
      rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
      · subst hieq; subst hreq
        exact ⟨nm.row, row', ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs',
          by rw [hrec_id', ← hrec_id]; exact hnm,
          by rw [hr_reset]; exact hrst, hmat⟩
      · exact ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
    · intro i r0 ends seqNo tos hop ts_p ts_v ts_e hs' hrst
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact hab_r nm.row row ends seqNo tos hop ts_p ts_v ts_e hslot (hr_reset ▸ hrst)
      · exact hab_r i r0 ends seqNo tos hop ts_p ts_v ts_e hs hrst
    · rintro ⟨i, r0, hs', hne, hdef⟩
      rw [hdm]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        exact hqueue.deferred_rows_sync ⟨nm.row, row, hslot, hr_state ▸ hne, hr_def ▸ hdef⟩
      · exact hqueue.deferred_rows_sync ⟨i, r0, hs, hne, hdef⟩
    · intro i r0 hs' hne hdef
      rw [hda]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact List.mem_append_left _ (hqueue.deferred_row_logged nm.row row hslot (hr_state ▸ hne) (hr_def ▸ hdef))
      · exact List.mem_append_left _ (hqueue.deferred_row_logged i r0 hs hne hdef)
    · intro i r0 hs' hne hdef
      rw [hda]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        exact (hqueue.deferred_tw_live nm.row row hslot (hr_state ▸ hne) (hr_def ▸ hdef)).frame
          hr_state (by rw [hr_timers]) hr_tw_at_far
      · exact hqueue.deferred_tw_live i r0 hs hne hdef
    · intro hrf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_reports]; exact hqueue.reports_owed_sound (hrep ▸ hrf) nm.row row hslot
      · exact hqueue.reports_owed_sound (hrep ▸ hrf) i r0 hs
    · intro hadvf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_retrans]; exact hqueue.advice_owed_sound (hadv ▸ hadvf) nm.row row hslot
      · exact hqueue.advice_owed_sound (hadv ▸ hadvf) i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports],
            hr_reports]
        exact hpend_p nm.row row hslot
      · exact hpend_p i r0 hs
    · intro nm' rep
      rw [hmem_p nm' rep]
      constructor
      · rintro ⟨i, r0, hs, hnm, hmem⟩
        rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
        · rw [hieq, hreq] at hnm; rw [hreq] at hmem
          exact ⟨nm.row, row', hs', by rw [hrec_id', ← hrec_id]; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]]; exact hmem⟩
        · exact ⟨i, r0, hs', hnm, hmem⟩
      · rintro ⟨i, r0, hs', hnm, hmem⟩
        rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
        · rw [hieq, ← hreq] at hnm; rw [← hreq] at hmem
          exact ⟨nm.row, row, hslot, by rw [hrec_id, ← hrec_id']; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]] at hmem; exact hmem⟩
        · exact ⟨i, r0, hs, hnm, hmem⟩
  have hrec := hreads.1 (tcpNameId nm) named
  have length : (subLog (tcpNameId nm) (toHostLog l)).length =
      TcpLayerTopRecoverable.total init + last.own.length := by
    have flattened := congrArg List.length hrec.ownEvents
    rw [hcs_nm] at flattened
    simpa [TcpLayerTopRecoverable.total] using flattened
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key :=
    TcpLayerTopRecoverable.current_key_csSnoc_prefix hcs_nm length (.entry e) i n
  have ordinary : ∀ n x u, HostEv.conn n x ∈ [hev] → x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    exact fun same => isDataUserEntry_not_wire he (.closed u .handOff) (Ev.entry.inj same)
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ [ev])) :=
    hto_snoc.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows.handOffs_complete ordinary
  have recipient : ∀ i r0 c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) i r0 c →
      r0.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ [ev])) cs' (slotRecordId i r0) c = true := by
    intro i r0 c active reopen
    rw [hto_snoc]
    obtain ⟨different, old⟩ := hact_back i r0 c active
    have same : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
      simp [cs', hother_id_ne i r0 different]
    rw [hostHandedOff_append_same same
      (fun j donor close t _ got closes _ =>
        TcpLayerTopFrameToListen.handOffRecipient_in_prefix hrows.handOffs_complete ordinary j donor close t got closes)
      (fun j n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame j n))
      (fun j _ n _ => congrArg (·.listening)
        (TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take j)) (currentFrame j n)))
      c (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
    exact hrows.handoff_recipient i r0 c old reopen
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ [ev]) := by
    apply TcpLayerTopRecoverable.handoffIsnFloor_append hrows.handoff_isn_floor
      hrows.handOffs_complete hto_snoc ordinary currentFrame
    intro i r0 c active k bound chosen
    obtain ⟨different, old⟩ := hact_back i r0 c active
    rw [show cs' (slotRecordId i r0) = cs (slotRecordId i r0) by
      simp [cs', hother_id_ne i r0 different]] at chosen
    exact ⟨i, r0, c, old, rfl, rfl, id, chosen⟩
  have timed (n : Nat) (member : n ∈ names (toHostLog (l ++ [ev]))) (c : Inc Msg)
      (found : c ∈ cs' n) (over : ended c.proto = true) :=
    closed_inc_ended_timed_of_rowsInv hclock' hreads' hreop_clean' hlisten_clean' member found over
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) := by
    refine hrows.keep (gen := hhost_gen) (complete := complete) (recipient := recipient) (floor := floor)
      (paws := hrows.paws_used.last (inc' := last') (fun n => (hnames_eq n).mp) hcs_nm (by simp [cs', last', withEntry])
        (fun n ne _ => by simp [cs', ne]) rfl)
      (sends := hrows.sends_covered.quiet (inc' := last') (added := []) (fun n => (hnames_eq n).mp) hcs_nm
        (by simp [cs', last', withEntry]) (fun n ne _ => by simp [cs', ne]) rfl
        (by rw [hproto_last', List.append_nil]))
      (firsts := hrows.first_values.sends (inc' := last') (added := []) (fun n => (hnames_eq n).mp) hcs_nm
        (by simp [cs', last', withEntry]) (fun n ne _ => by simp [cs', ne]) rfl
        (by rw [hproto_last', List.append_nil]))
      (fun _ hnm => (hnames_eq _).mp hnm)
      ⟨?_, fun i r0 hs' => (hall i r0 hs').toRowClauses, hreop_clean', hlisten_clean', ?_,
        fun i r0 hs' => (hall i r0 hs').slot_wf, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hrows.count_ok; exact ⟨n, by rw [hcnt]; exact hc, hle⟩
    · intro nm' hnm' inc hinc hcr
      have hnm_l := (hnames_eq nm').mp hnm'
      by_cases heq : nm' = tcpNameId nm
      · subst heq
        simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
        rcases hinc with hp | rfl
        · exact hrows.all_syns_ws _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · rw [hproto_last'] at hcr ⊢
          exact hrows.all_syns_ws _ hnm_l last (by rw [hcs_nm]; simp) hcr
      · simp only [cs', heq, ↓reduceIte] at hinc
        exact hrows.all_syns_ws _ hnm_l inc hinc hcr
    · intro nm' hnm' inc hinc hno
      have hnm_l := (hnames_eq nm').mp hnm'
      by_cases isLast : nm' = tcpNameId nm ∧ inc = last'
      · obtain ⟨rfl, rfl⟩ := isLast
        refine closedIncOk_snoc_dataUser he lastOk ?_
        have over : ended last'.proto = true := by rw [hproto_last']; exact lastOk.1
        have after := timed _ hnm' _ hinc over
        rw [hproto_last'] at after
        exact after
      · have hinc_l : inc ∈ cs nm' := by
          by_cases heq : nm' = tcpNameId nm
          · subst heq
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
            rcases hinc with hp | same
            · rw [hcs_nm]; exact List.mem_append_left _ hp
            · exact absurd ⟨rfl, same⟩ isLast
          · simpa [cs', heq] using hinc
        have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm' inc := by
          rintro ⟨i, r0, hs, hne0, hnm0, hm0⟩
          by_cases hi : i = nm.row
          · subst hi
            obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
            rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
            exact hne0 closed
          · exact hno ⟨i, r0, (hslot_fwd i r0 hs).resolve_left (fun h => hi h.1) |>.2,
              hne0, hnm0, by rw [← hnm0]; exact hmatch_other i r0 inc hi (hnm0 ▸ hm0)⟩
        obtain ⟨hend, hunt, _⟩ := hrows.closed_inc_ended nm' hnm_l inc hinc_l hno_l
        exact ⟨hend, hunt, timed _ hnm' _ hinc hend⟩
    · intro i j r1 r2 hne hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rw [closed'] at hf1; exact hf1.elim
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · rw [closed'] at hf2; exact hf2.elim
        · exact hrows.unique_tcb i j r1 r2 hne h1 h2 hf1 hf2
    · exact fun i r0 inc' active => (hall i r0 active.1).reopen_saved_sync inc' active.2
  have hnb' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    { rto_floor := fun j r inc ha => (hall j r ha.1).rto_floor inc ha.2
      persist_floor := fun j r inc ha => (hall j r ha.1).persist_floor inc ha.2
      persist_at_una := fun j r inc ha => (hall j r ha.1).persist_at_una inc ha.2
      time_wait_exact := fun j r inc ha => (hall j r ha.1).time_wait_exact inc ha.2
      time_wait_only := fun j r hs => (hall j r hs).time_wait_only
      user_timeout_valid := fun j r hs => (hall j r hs).user_timeout_valid
      idle_positive_and_eligible := fun j r hs => (hall j r hs).idle_positive_and_eligible
      idle_deadlines_exact := fun j r hs => (hall j r hs).idle_deadlines_exact
      rtt_min_floor := fun j r hs => (hall j r hs).rtt_min_floor
      timers_wake_eq := fun j r hs => (hall j r hs).timers_wake_eq }
  have hdue' : DueInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha =>
        (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      unacked_retransmit_armed := fun j r inc ha => (hall j r ha.1).unacked_retransmit_armed inc ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      window_waits := fun j r inc ha => (hall j r ha.1).window_waits inc ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      text_kept := fun j r inc ha => (hall j r ha.1).text_kept inc ha.2
      resend_kept := fun j r inc ha => (hall j r ha.1).resend_kept inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha =>
        (hall j r ha.1).pending_report_pullable inc ha.2 }
  refine ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', fun hrecover => ?_⟩
  have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
  have latestLe : r.latest l ≤ t := latest_le_clock l now
  have lastTimed := lastOk.2.2 (recoverable_of_ge hrecover latestLe)
  refine recoverable_of_tcpTopInv_step hrecover hclock hreads hrows hclock' hqueue' hreads' hrows'
    hsub latestLe (Nat.le_of_eq hlat') ?_ ?_
    (unmatchedIcmpOk_append unmatched (by simp [ev]))
    (pathAndReceiveOk_append pathOk (by simp [ev, CallsEv.sizeQuiet]))
  · intro i r0 inc' active
    obtain ⟨different, old⟩ := hact_back i r0 inc' active
    exact .inl ⟨by simp [cs', hother_id_ne i r0 different], old.in_names⟩
  · intro nm' hnm' inc hinc hno
    by_cases isLast : nm' = tcpNameId nm ∧ inc = last'
    · obtain ⟨rfl, rfl⟩ := isLast
      rw [hproto_last']
      exact .inr ⟨ackDeadlinesOkCalls_mono hsub lastTimed.1, finishedAckOkCalls_mono hsub lastTimed.2⟩
    · refine .inl ⟨(hnames_eq nm').mp hnm', ?_, ?_⟩
      · by_cases heq : nm' = tcpNameId nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
          rcases hinc with hp | same
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨rfl, same⟩ isLast
        · simpa [cs', heq] using hinc
      · rintro ⟨_, _, _, _, _, hm⟩
        have over := (hrows'.closed_inc_ended nm' hnm' inc hinc hno).1
        rw [hm.not_ended] at over
        cases over

#print axioms closed_dataUser_step
end TcpLayerTopDataUserClosed
