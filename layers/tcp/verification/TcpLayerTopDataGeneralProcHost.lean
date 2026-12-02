import TcpLayerTopDataGeneralProcEvs
import TcpLayerTopDataGeneralProcRow
import TcpLayerTopDataGeneralUrgentReport
import TcpLayerTopCloseReports
import TcpLayerTopDataRelOnTime

/-! # The `.process` step, host side (`TcpLayerTopDataGeneralProcHost`)

`arrive_process_step_rel`: a `.process` arrival on the row in slot `at_`
(any state with a four-tuple but TIME-WAIT) logs `procEv nm inc.pair x m` and
then internal events of `nm` at the call's clock, and leaves the row `row'`
(not CLOSED, not LISTEN). Given the new logs' `HostReads` (`hR'`, with the
record's last log `inc'`) and every per-slot clause at slot `at_` for `row'`
(`ProcRowOk`), `TcpTopRel` holds after the events, every event is at the
call's clock, and no deadline is missed (`OnTime`), provided the record's own
ACK deadlines hold after it (`hack'`).

The step moves every other slot, the host queue, the clock and `Kept`
itself; it reads nothing of the row's state, so the handshake, data and close
phases all use it. An urgent report updates the actual row's urgent slot
and the corresponding entry in the pending-report log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralProcHost

open TcpLayerArrive (ok_inj)

/-- Two logs that follow the same earlier logs start the same way when one is
reopened: only `nextStart` can make a log reopened. -/
private theorem linked_last_reopened {M : Type} :
    ∀ (before : Option (Conn M)) (xs : List (Conn M)) (a b : Conn M),
      Linked before (xs ++ [a]) → Linked before (xs ++ [b]) → xs ≠ [] →
      b.start = .reopened → a.start = .reopened
  | _, [], _, _, _, _, hne, _ => absurd rfl hne
  | bf, [c], a, b, ha, hb, _, hs => by
    have ha' : Follows bf c a := ha.1
    have hb' : Follows bf c b := hb.1
    rcases ha'.2.1 with h | ⟨hl, hf⟩
    · rcases hb'.2.1 with h' | ⟨_, hf'⟩
      · rw [h, ← h', hs]
      · rw [hs] at hf'; cases hf'
    · rcases hb'.2.1 with h' | ⟨_, hf'⟩
      · rw [← h', hs] at hl; cases hl
      · rw [hs] at hf'; cases hf'
  | bf, c :: d :: t, a, b, ha, hb, _, hs =>
    linked_last_reopened (some c) (d :: t) a b ha.2 hb.2 (by simp) hs

/-- A live row's last log matches it (`RowsInv.slot_wf`). -/
theorem activeRowInc_old {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {r0 : conn.Conn Bf Rn} {inc0 : Inc Msg}
    (hs : SlotSome mem s i r0) (hne : r0.state ≠ .Closed)
    (hgl : (cs (slotRecordId i r0)).getLast? = some inc0) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
  have hwf := hRows.slot_wf i r0 hs
  cases hst : r0.state with
  | Closed => exact absurd hst hne
  | Listen =>
    obtain ⟨_, inc1, hgl1, hm1, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
    rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
  | TimeWait =>
    have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
    have hY := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_i
    repeat (first
      | (obtain ⟨inc1, hgl1, hm1, _⟩ := hY
         rw [hgl1] at hgl
         obtain rfl := Option.some.inj hgl
         exact hm1)
      | replace hY := hY.2)

private theorem row_pending_urgent_membership {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {n : Nat} (hclose : row'.reports.close = row.reports.close)
    (hicmp : row'.reports.icmp = row.reports.icmp) (hr1 : row'.reports.r1 = row.reports.r1)
    (habandoned : row'.reports.abandoned = row.reports.abandoned)
    (hu : row'.reports.urgent = true) (hn : row'.reports.urgent_remaining.val = n) (r : Report) :
    r ∈ rowPendingReports row' ↔
      r = .urgent n ∨ (r ∈ rowPendingReports row ∧ ∀ k, r ≠ .urgent k) := by
  unfold rowPendingReports
  rw [hclose, hicmp, hr1, habandoned, hu, hn]
  by_cases hur : ∃ k, r = .urgent k
  · obtain ⟨k, rfl⟩ := hur
    cases hcl : row.reports.close <;> cases hi : row.reports.icmp.active <;>
      cases hr : row.reports.r1 <;> simp [hcl, hi, hr, List.mem_append]
  · have hne (k : Nat) : r ≠ .urgent k := fun he => hur ⟨k, he⟩
    cases close : row.reports.close <;> cases icmp : row.reports.icmp.active <;>
      cases r1 : row.reports.r1 <;> cases urgent : row.reports.urgent <;>
      simp [close, icmp, r1, urgent, List.mem_append, hne]

open TcpLayerTopDataGeneralUrgentReport in
private theorem matched_reports_after_urgent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {nm n : Nat} {prs : List (Nat × Report)}
    (hslot : SlotSome mem s at_ row) (hslot' : SlotSome mem s' at_ row')
    (hnm : slotRecordId at_ row = nm) (hnm' : slotRecordId at_ row' = nm)
    (hother : ∀ i (r : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r ≠ nm)
    (hforward : ∀ i r, SlotSome mem s i r → (i = at_ ∧ r = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r))
    (hback : ∀ i r, SlotSome mem s' i r → (i = at_ ∧ r = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r))
    (hnd : prs.Nodup)
    (hold : ∀ a r, (a, r) ∈ prs ↔
      ∃ i b, SlotSome mem s i b ∧ slotRecordId i b = a ∧ r ∈ rowPendingReports b)
    (hrow : ∀ r, r ∈ rowPendingReports row' ↔
      r = .urgent n ∨ (r ∈ rowPendingReports row ∧ ∀ k, r ≠ .urgent k)) :
    (upsertReport prs nm (.urgent n)).Nodup ∧
    ∀ a r, (a, r) ∈ upsertReport prs nm (.urgent n) ↔
      ∃ i b, SlotSome mem s' i b ∧ slotRecordId i b = a ∧ r ∈ rowPendingReports b := by
  have hurg k (hk : (nm, .urgent k) ∈ prs) : .urgent k ∈ rowPendingReports row := by
    obtain ⟨i, b, hi, hid, hr⟩ := (hold nm (.urgent k)).mp hk
    rcases hforward i b hi with ⟨rfl, rfl⟩ | ⟨hne, _⟩
    · exact hr
    · exact (hother i b hne hid).elim
  have huniq k k' (hk : (nm, .urgent k) ∈ prs) (hk' : (nm, .urgent k') ∈ prs) : k = k' :=
    Report.urgent.inj (TcpLayerTopCloseReports.rowPendingReports_sameSlot_eq row
      (hurg k hk) (hurg k' hk') rfl)
  obtain ⟨hnd', hmem⟩ := upsertReport_urgent_spec nm n prs hnd huniq
  refine ⟨hnd', fun a r => ?_⟩
  rw [hmem]
  constructor
  · rintro (hnew | ⟨hprev, hnone⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnew
      exact ⟨at_, row', hslot', hnm', (hrow _).mpr (Or.inl rfl)⟩
    · obtain ⟨i, b, hi, hid, hr⟩ := (hold a r).mp hprev
      rcases hforward i b hi with ⟨hidx, hrow_eq⟩ | ⟨_, hs⟩
      · subst i; subst b
        exact ⟨at_, row', hslot', hnm'.trans (hnm.symm.trans hid),
          (hrow r).mpr (Or.inr ⟨hr, fun k he => hnone ⟨k, Prod.ext (hid.symm.trans hnm) he⟩⟩)⟩
      · exact ⟨i, b, hs, hid, hr⟩
  · rintro ⟨i, b, hi, hid, hr⟩
    rcases hback i b hi with ⟨hidx, hrow_eq⟩ | ⟨hne, hs⟩
    · subst i; subst b
      rcases (hrow r).mp hr with hrnew | ⟨hprev, hnone⟩
      · exact Or.inl (Prod.ext (hid.symm.trans hnm') hrnew)
      · exact Or.inr ⟨(hold a r).mpr ⟨at_, row, hslot, hnm.trans (hnm'.symm.trans hid), hprev⟩,
          fun ⟨k, he⟩ => hnone k (congrArg Prod.snd he)⟩
    · exact Or.inr ⟨(hold a r).mpr ⟨i, b, hs, hid, hr⟩,
        fun ⟨_, he⟩ => hother i b hne (hid.trans (congrArg Prod.fst he))⟩

/-- `arrive_process_step_rel` with the witness facts of the grown log at `cs'`. -/
theorem arrive_process_step_rel_with {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) x.t e)
    (hno_rep : urg = none → ∀ e ∈ rest, ∀ r, e ≠ .queueReport (slotRecordId at_ row) x.t r)
    (hurgent_events : ∀ n, urg = some n →
      (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
        [.queueReport (slotRecordId at_ row) x.t (.urgent n)])
    -- The record's logs after the events:
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)) cs')
    (hcarried' : inc'.carried = inc.carried)
    (hsyns' : TcpProtoSpec.crossingSyns inc'.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hack' : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      AckDeadlinesOkCalls (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
          (slotRecordId at_ row) inc'.agreed inc'.proto ∧
        ∀ idx r, inc'.proto[idx]? = some (.received r) →
          needsAck inc'.agreed (inc'.proto.take idx) r = true →
          r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
          (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
          AckDeferredBelow (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
            (slotRecordId at_ row) r)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    -- The row after the arrival:
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hst'_cl : row'.state ≠ .Closed)
    (hst'_lis : row'.state ≠ .Listen)
    (hnow' : row'.now.val ≤ s'.clock.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrep_row : urg = none → row'.reports.pending = row.reports.pending ∧
      rowPendingReports row' = rowPendingReports row)
    (hurgent_row : ∀ n, urg = some n →
      row'.reports.pending = true ∧ row'.reports.close = row.reports.close ∧
      row'.reports.icmp = row.reports.icmp ∧ row'.reports.r1 = row.reports.r1 ∧
      row'.reports.abandoned = row.reports.abandoned ∧
      row'.reports.urgent = true ∧ row'.reports.urgent_remaining.val = n)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hdtw : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive s.deferred_at row')
    (hok : ProcRowOk mem laws config key s'
      (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc') :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t ∧
    RowsInv mem laws config key s' cs' (l ++ es) ∧ NotBeforeInv mem laws s' cs' (l ++ es) ∧
      DueInv mem laws s' cs' (l ++ es) := by
  intro r t es
  set nm := slotRecordId at_ row with hnm_def
  have hne_cl : row.state ≠ .Closed := by
    intro hc; rw [hc] at hft; exact hft
  have hnot_lis : row.state ≠ .Listen := by
    intro hc; rw [hc] at hft; exact hft
  have hclk := hrel.clock_inv
  have hq_inv := hrel.host_queue
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val := hclk.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  have hxt' : x.t = t := hxt
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hs'_clk_t : s'.clock.val = t := by rw [hs'_clk, ht_val]
  -- Slots of `s'` against slots of `s`.
  have hslot_at' : SlotSome mem s' at_ row' := by
    obtain ⟨n, hn, hlt, _⟩ := hslot; exact ⟨n, by rw [hs'_cnt]; exact hn, hlt, hs'_at⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 →
      (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; rw [hs'_at] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · rw [hs'_other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← hs'_cnt]; exact hn, hlt, hr⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 →
      (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; obtain ⟨_, _, _, hr0⟩ := hslot; rw [hr0] at hr
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · exact Or.inr ⟨hi, n, by rw [hs'_cnt]; exact hn, hlt, by rw [hs'_other i hi]; exact hr⟩
  have hrec_id' : slotRecordId at_ row' = nm := by
    simp only [nm, slotRecordId, hgen]
  have hother_id_ne : ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ nm := by
    intro i r0 hi heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
        { row := at_, generation := row.generation } := tcpNameId_inj heq
    exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  -- The burst's host events.
  have hquiet : ∀ h0 ∈ toHostLog es, QuietOf nm x.t h0 := quietOf_burst hrest
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    constructor
    · rintro (hn | hn)
      · exact hn
      · rw [names_of_quiet hquiet n hn]; exact hmatch0.in_names
    · exact Or.inl
  have hsub_old : ∀ z ∈ l, z ∈ l ++ es := fun _ hz => List.mem_append_left _ hz
  -- 1. `At` and the clock.
  have hat' : r.At t es := by
    intro e0 he0 te hte
    have h0 := time_burst (p := inc.pair) (m := m) hrest e0 he0
    simp only [r, tcpHostForm, HostCalls.form] at hte
    rw [h0, Option.some.injEq] at hte
    rw [← hte, hxt']
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_append_at hclk.non_decreasing hle_l hat'
  have hlat_gen : ∀ (es' L : List (CallsEv Msg)), r.latest L ≤ t →
      (∀ e ∈ es', e.time = some t) → es' ≠ [] → r.latest (L ++ es') = t := by
    intro es'
    induction es' with
    | nil => intro L _ _ hne; exact absurd rfl hne
    | cons e es' ih =>
      intro L hle hall _
      have h1 : r.latest (L ++ [e]) = t := latest_snoc_at hle (hall e List.mem_cons_self)
      rw [show L ++ e :: es' = (L ++ [e]) ++ es' by simp]
      cases es' with
      | nil => simpa using h1
      | cons e2 es2 =>
        exact ih (L ++ [e]) (le_of_eq h1) (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))
          (List.cons_ne_nil _ _)
  have hlat' : r.latest (l ++ es) = t :=
    hlat_gen es l hle_l (fun e he => by
      rw [← hxt']; exact time_burst (p := inc.pair) (m := m) hrest e he) (List.cons_ne_nil _ _)
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) :=
    { key_eq := by rw [hs'_key]; exact hclk.key_eq
      non_decreasing := hnd'
      clock_eq := by rw [hs'_clk_t, hlat']
      host_time_le := fun e0 he0 ta hta => by
        rw [toHostLog_append, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
        · rw [time_of_quiet hquiet e0 he0 ta hta, hxt', hs'_clk_t]
      owed_cap_pos := by rw [hs'_owed]; exact hclk.owed_cap_pos
      owed_cap_ok := by rw [hs'_owed]; exact hclk.owed_cap_ok
      owed_len_le := by rw [hs'_owed, hs'_len]; exact hclk.owed_len_le
      owed_start_lt := by rw [hs'_owed, hs'_start]; exact hclk.owed_start_lt
      turn_bound := fun n hn hpos => by
        rw [hs'_turn]; exact hclk.turn_bound n (by rw [← hs'_cnt]; exact hn) hpos
      deferred_clock := fun hdm => by
        rw [hs'_da, hs'_clk]
        exact Nat.le_trans (hclk.deferred_clock (by rw [← hs'_dm]; exact hdm)) (by omega)
      row_now_le := fun i r0 hs0 => by
        rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hnow'
        · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
      row_ecn_hold_clock := fun i r0 hs0 => by
        rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hok.ecn_hold_clock
        · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega)
      row_fresh_isn := fun i r0 hs0 => by
        rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hok.fresh_isn
        · exact (hclk.row_fresh_isn i r0 hs).clock_mono (by rw [hs'_clk]; omega) }
  -- 2. `HostQueueInv`.
  have hst'_ft : HasFourTuple row'.state := by
    cases hs : row'.state <;> simp_all [HasFourTuple]
  have hrow_live : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot hne_cl
  have hrow'_live : row'.reset = conn.Reset.None := hok.live_no_reset hst'_cl
  have hq' : HostQueueInv mem laws s' (l ++ es) := by
    obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq_inv.owed_match
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    have howed_l' : owedState (l ++ es) = owedState l := owedState_append_burst hrest l
    refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [hs'_len]; exact hlen_ost,
        fun k hk => by rw [hs'_owed, hs'_start]; exact hrep_ost k (by rw [← hs'_len]; exact hk),
        hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi, hrid, hrst, hom⟩ := hab_fwd nm0 entry hmem
      rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0; rw [hrow_live] at hrst; cases hrst
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi', hrid, hrst, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi hrst
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; rw [hrow'_live] at hrst; cases hrst
      · exact hab_bwd i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi0 hrst
    · rintro ⟨i, r0, hsi, hne0, hdef0⟩
      rw [hs'_dm]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hq_inv.deferred_rows_sync ⟨at_, row, hslot, hne_cl, by rw [← hdef']; exact hdef0⟩
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef0⟩
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']
        exact List.mem_append_left _ (hq_inv.deferred_row_logged at_ row hslot hne_cl
          (by rw [← hdef']; exact hdef0))
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef0)
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hdtw hdef0
      · exact hq_inv.deferred_tw_live i r0 hsi0 hne0 hdef0
    · intro hdo; rw [hs'_len]; exact hq_inv.deferred_owed_imp (by rw [← hs'_dm]; exact hdo)
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro i r0 hsi
      have hflags : s.reports_owed = false ∧ row.reports.pending = false ∧ row'.reports.pending = false := by
        simpa only [Bool.or_eq_false_iff, and_assoc] using hs'_rep.symm.trans hro
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hflags.2.2
      · exact hq_inv.reports_owed_sound hflags.1 i r0 hsi0
    · intro hao i r0 hsi
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hadv_row]; exact hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) at_ row hslot
      · exact hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) i r0 hsi0
    · cases urg with
      | none =>
        obtain ⟨hrow_pending, hrow_reports⟩ := hrep_row rfl
        refine ⟨prs, pendingReports_append_burst hrest (hno_rep rfl) hprs, hnodup_prs,
          fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
        · rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            rw [hrow_pending, hrow_reports]; exact hpend_iff at_ row hslot
          · exact hpend_iff i r0 hsi0
        · rw [hprs_iff nm0 rp]
          constructor
          · rintro ⟨i, r0, hsi, hrid, hrp⟩
            rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
            · subst i; subst r0
              exact ⟨at_, row', hslot_at', hrec_id'.trans hrid, by rwa [hrow_reports]⟩
            · exact ⟨i, r0, hsi', hrid, hrp⟩
          · rintro ⟨i, r0, hsi, hrid, hrp⟩
            rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
            · subst i; subst r0
              exact ⟨at_, row, hslot, hrec_id'.symm.trans hrid, by rwa [hrow_reports] at hrp⟩
            · exact ⟨i, r0, hsi0, hrid, hrp⟩
      | some n =>
        obtain ⟨hrow_pending, hclose, hicmp, hr1, habandoned, hu, hn⟩ := hurgent_row n rfl
        have hrow_reports := row_pending_urgent_membership hclose hicmp hr1 habandoned hu hn
        obtain ⟨hnd, hmem⟩ := matched_reports_after_urgent hslot hslot_at' rfl hrec_id'
          hother_id_ne hslot_fwd hslot_rel hnodup_prs hprs_iff hrow_reports
        refine ⟨upsertReport prs nm (.urgent n), ?_, hnd, fun i r0 hsi => ?_, hmem⟩
        · rw [pendingReports_append_burst_reports hrest hprs]
          exact congrArg (pendingReportsFrom prs) (hurgent_events n rfl)
        · rcases hslot_rel i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
          · rw [hrow_pending]
            refine ⟨fun _ hnil => ?_, fun _ => rfl⟩
            have hh := (hrow_reports (.urgent n)).mpr (Or.inl rfl)
            rw [hnil] at hh
            cases hh
          · exact hpend_iff i r0 hsi0
  -- 3. `RowMatchesInc` of the processed row and of every other row.
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' := by
    have hY := (TcpLayerTopInv.RowSlotWf.connected hok.slot_wf) hst'_ft
    rw [← hrec_id']
    repeat (first
      | exact hY.1
      | (replace hY := hY.2))
  have hmatch_other : ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i r0) r0 inc0 := by
    intro i r0 inc0 hne_i hm0
    have hne_n : slotRecordId i r0 ≠ nm := hother_id_ne i r0 hne_i
    exact { hm0 with
      in_names := (hnames_eq _).mpr hm0.in_names
      listen_sync := fun hlis => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
        refine ⟨h1, h2, h3, ?_, h5, ?_⟩
        · rw [toHostLog_append, awaitsAt_append_quiet hquiet]; exact h4
        · rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append,
            subLog_of_quiet_ne hquiet hne_n, List.append_nil]
          exact h6
      syn_recv_listen_carried := fun received passive restored => by
        have carried := hm0.syn_recv_listen_carried received passive restored
        rw [toHostLog_append, awaitsAt_append_quiet hquiet]
        exact carried }
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hgl_at : (cs' (slotRecordId at_ row')).getLast? = some inc' := by
    rw [hrec_id', hcs'_nm]; simp
  -- 4. `RowsInv`.
  have hreop_clean' : ∀ nm0 ∈ names (toHostLog (l ++ es)), ∀ inc0 ∈ cs' nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (hnames_eq nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.reopen_no_syn_data _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp)
          y m0 hcar
      · have hstart : inc.start = .reopened := by
          have hrA := hR.1 _ hnm_l
          have hrB := hR'.1 _ hnm0
          rw [hcs_nm] at hrA
          rw [hcs'_nm] at hrB
          by_cases hinit : init = []
          · subst hinit
            obtain ⟨c, r0, hc, hcs, -⟩ := hrB.1
            simp only [List.nil_append, List.cons.injEq] at hc
            rw [← hc.1] at hcs
            rw [hcs] at hcar
            cases hcar.1
          · have ha := hrA.2.1
            have hb := hrB.2.1
            simp only [List.map_append, List.map_cons, List.map_nil] at ha hb
            exact linked_last_reopened none (init.map Inc.toConn) inc.toConn inc0.toConn ha hb
              (by simpa using hinit) hcar.1
        exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0
          ⟨hstart, by rw [← hcarried']; exact hcar.2⟩
    · rw [hcs'_other nm0 heq] at hinc0
      exact hRows.reopen_no_syn_data _ hnm_l inc0 hinc0 y m0 hcar
  have currentNoListen : nextStart inc'.toConn ≠ .listen := by
    intro next
    cases last : inc'.proto.getLast? with
    | none => simp [nextStart, last] at next
    | some event =>
      cases event with
      | received received =>
        have action : received.d.action = .toListen := by
          by_contra other
          by_cases reopen : received.d.action = .reopen <;>
            simp [nextStart, last, other, reopen] at next
        obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
        have live := hmatch'.not_ended
        rw [shape] at live
        unfold ended at live
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append] at live
        simp [action] at live
      | closed time cause =>
        obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
        have live := hmatch'.not_ended
        rw [shape, TcpLayerTopHandshakeReclaim.ended_snoc_closed] at live
        cases live
      | _ => simp [nextStart, last] at next
  have listenClean : ∀ nm0 ∈ names (toHostLog (l ++ es)), ∀ inc0 ∈ cs' nm0,
      nextStart inc0.toConn = .listen → proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 named inc0 member next
    have oldNamed := (hnames_eq nm0).mp named
    by_cases same : nm0 = nm
    · subst nm0
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hRows.listen_start_clean nm oldNamed inc0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · exact False.elim (currentNoListen next)
    · rw [hcs'_other nm0 same] at member
      exact hRows.listen_start_clean nm0 oldNamed inc0 member next
  have hRows' : RowsInv mem laws config key s' cs' (l ++ es) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreop_clean', listenClean,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hs'_cnt]; exact hc, hle⟩
    · intro i r0 g hs0 hnm
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.gen_mono g hnm
      · exact hRows.gen_mono i r0 g hs ((hnames_eq _).mp hnm)
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.cold_mask_sound
      · exact hRows.cold_mask_sound i r0 hs
    · intro i r0 hs0 hne0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.live_no_reset hne0
      · exact hRows.live_no_reset i r0 hs hne0
    · intro i r0 hs0 hne0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.live_no_close_report hne0
      · exact hRows.live_no_close_report i r0 hs hne0
    · intro i r0 hs0 established
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.est_fin_none established
      · exact hRows.est_fin_none i r0 hs established
    · intro i r0 hs0 established
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.est_recv_fin established
      · exact hRows.est_recv_fin i r0 hs established
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.rx_shift_eq
      · exact hRows.rx_shift_eq i r0 hs
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.retrans_limits_wf
      · exact hRows.retrans_limits_wf i r0 hs
    · intro i r0 hs0 hft0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.syn_una_iss_sync hft0
      · exact hRows.syn_una_iss_sync i r0 hs hft0
    · intro i r0 hs0 hft0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.ts_offset_sync hft0
      · exact hRows.ts_offset_sync i r0 hs hft0
    · intro i r0 hs0 hft0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.receive_shift_sync hft0
      · exact hRows.receive_shift_sync i r0 hs hft0
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.pre_sync_clean
      · exact hRows.pre_sync_clean i r0 hs
    · intro i r0 hs0 hft0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.send_max_le_buf hft0
      · exact hRows.send_max_le_buf i r0 hs hft0
    · intro nm0 hnm0 inc0 hinc0 hcr
      have hnm_l := (hnames_eq nm0).mp hnm0
      by_cases heq : nm0 = nm
      · subst heq
        rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
        rcases hinc0 with hp | rfl
        · exact hRows.all_syns_ws _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · exact hsyns' hcr
      · rw [hcs'_other nm0 heq] at hinc0
        exact hRows.all_syns_ws _ hnm_l inc0 hinc0 hcr
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0
        have hwf := hok.slot_wf
        repeat (first
          | (refine ⟨fun hl => absurd hl hst'_lis, fun hft' => ?_⟩
             have hY := hwf.2 hft'
             repeat (first
               | exact ⟨inc', hgl_at, hY.1, hY.2⟩
               | (refine ⟨hY.1, ?_⟩; replace hY := hY.2)))
          | (refine ⟨hwf.1, ?_⟩; replace hwf := hwf.2))
      · have hwf := hRows.slot_wf i r0 hs
        have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
          hcs'_other _ (hother_id_ne i r0 hne_i)
        repeat (first
          | (refine ⟨fun hl => ?_, fun hft' => ?_⟩
             · have hY := hwf.1 hl
               obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hY
               exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩
             · have hY := hwf.2 hft'
               repeat (first
                 | (obtain ⟨inc0, hgl, hm0, hg⟩ := hY
                    exact ⟨inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩)
                 | (refine ⟨hY.1, ?_⟩; replace hY := hY.2)))
          | (refine ⟨hwf.1, ?_⟩; replace hwf := hwf.2))
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', hst'_cl, hrec_id', hmatch'⟩ hno
        · rw [hcs'_other nm0 heq] at hinc0; exact hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        by_cases hi : i = at_
        · subst i
          obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
          rw [hr0] at hr1; have hr_eq := Option.some.inj (ok_inj hr1); subst hr_eq
          have hnm_eq : nm0 = nm := hnm_i.symm
          subst hnm_eq
          rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
            have hend_t := linked_init_ended hlk inc0 hp
            rw [hm0.not_ended] at hend_t; cases hend_t
          · exact hno ⟨at_, row', hslot_at', hst'_cl, hrec_id', hmatch'⟩
        · exact hno ⟨i, r0, ((hslot_fwd i r0 hs).resolve_left (fun h0 => hi h0.1)).2,
            hne0, hnm_i, by rw [← hnm_i]; exact hmatch_other i r0 inc0 hi (hnm_i ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hinc_l hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclk' hR' hreop_clean' listenClean hnm0 hinc0 hend⟩
    · intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1
        rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; exact absurd rfl hne_ij
        · rw [hends]; exact hRows.unique_tcb at_ j row r2 hne_ij hslot h2 hft hf2
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hends]
          exact hRows.unique_tcb i at_ r1 row hne_ij h1 hslot hf1 hft
        · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
    · intro i j r1 r2 hne_ij hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1; exact absurd hl1 hst'_lis
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; exact absurd hl2 hst'_lis
        · exact hRows.unique_listen i j r1 r2 hne_ij h1 h2 hl1 hl2
    · intro i r0 inc0 hact_i hftw
      rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0; rw [hok.from_tw_clear] at hftw; cases hftw
      · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
          hcs'_other _ (hother_id_ne i r0 hne_i)
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
          rw [← hcs_eq]; exact hact_i.2.2.1
        have hm0 := activeRowInc_old hRows hs hact_i.2.1 hgl
        have hact0 : ActiveRowInc mem laws s cs l i r0 inc0 := ⟨hs, hact_i.2.1, hgl, hm0⟩
        obtain ⟨h1, h2, sv, pre, prev, saved, hcs_pre, hrest0, hrest0Seat⟩ :=
          hRows.reopen_saved_sync i r0 inc0 hact0 hftw
        exact ⟨h1, h2, sv, pre, prev, saved, by rw [hcs_eq]; exact hcs_pre, hrest0, hrest0Seat⟩
  -- An active row of the new state is the processed one or an old one.
  have hact_to_old : ∀ i r0 inc0, ActiveRowInc mem laws s' cs' (l ++ es) i r0 inc0 →
      (i = at_ ∧ r0 = row' ∧ inc0 = inc') ∨ (i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc0) := by
    intro i r0 inc0 hact_i
    rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
    · subst i; subst r0; left
      have hgl := hact_i.2.2.1; rw [hgl_at] at hgl
      exact ⟨rfl, rfl, (Option.some.inj hgl).symm⟩
    · right
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
        hcs'_other _ (hother_id_ne i r0 hne_i)
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
        rw [← hcs_eq]; exact hact_i.2.2.1
      exact ⟨hne_i, hs, hact_i.2.1, hgl, activeRowInc_old hRows hs hact_i.2.1 hgl⟩
  -- 5. `NotBeforeInv`.
  have hNB' : NotBeforeInv mem laws s' cs' (l ++ es) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i hne0
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.rto_floor hne0
      · exact hNB.rto_floor i r0 inc0 hact0 hne0
    · intro i r0 inc0 hact_i hne0
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.persist_floor hne0
      · exact hNB.persist_floor i r0 inc0 hact0 hne0
    · intro i r0 inc0 hact_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.persist_at_una
      · exact (hNB.persist_at_una i r0 inc0 hact0).clock_mono (by rw [hs'_clk]; omega)
    · intro i r0 inc0 hact_i htw
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.time_wait_exact htw
      · exact hNB.time_wait_exact i r0 inc0 hact0 htw
    · intro i r0 hs0 hne_tw
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.time_wait_only hne_tw
      · exact hNB.time_wait_only i r0 hs hne_tw
    · intro i r0 hs0 hut_ne
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.user_timeout_valid hut_ne
      · exact hNB.user_timeout_valid i r0 hs hut_ne
    · intro i r0 hs0 hid_ne
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.idle_positive_and_eligible hid_ne
      · exact hNB.idle_positive_and_eligible i r0 hs hid_ne
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.idle_deadlines_exact
      · exact hNB.idle_deadlines_exact i r0 hs
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.rtt_min_floor
      · exact hNB.rtt_min_floor i r0 hs
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.timers_wake_eq
      · exact hNB.timers_wake_eq i r0 hs
  -- 6. `DueInv`.
  have hDue' : DueInv mem laws s' cs' (l ++ es) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i how_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.owed_conn_replies how_ne
      · exact hDue.owed_conn_replies i r0 inc0 hact0 how_ne
    · intro i r0 inc0 hact_i hss_i hnx
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.active_open_syn_due hss_i hnx
      · exact (hDue.active_open_syn_due i r0 inc0 hact0 hss_i hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hs'_clk]; omega)⟩)
    · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.ack_deadline_armed idx rx hidx hneeds hno_ack
      · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx hact0 hidx hneeds hno_ack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
        · exact Or.inl h1'
        · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
          rcases hsub with hdb | hle_c
          · exact Or.inl (ackDeferredBelow_mono hsub_old hdb)
          · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
        · exact Or.inr (Or.inr h3')
    · intro i r0 inc0 t0 hact_i heo
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.unacked_rto_armed t0 heo
      · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i r0 inc0 t0 hact0 heo
        refine ⟨hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hlt
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.unacked_retransmit_armed hlt
      · exact (hDue.unacked_retransmit_armed i r0 inc0 hact0 hlt).imp_right
          (fun h => h.imp_left (fun hsat => hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 b0 hact_i hpw hbuf
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.zwp_armed b0 hpw hbuf
      · obtain ⟨hz1, hz2⟩ := hDue.zwp_armed i r0 inc0 b0 hact0 hpw hbuf
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inl hrt_zwp))
          · exact Or.inr (Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega))))
        · rcases hz2 hlt with hrd | hrt | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hrt)
          · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.fin_queued_progress hfin
      · rcases hDue.fin_queued_progress i r0 inc0 hact0 hfin with hrd | hlt | hp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (Or.inl hp))
        · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin huna hbuf
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.fin_queued_ready hfin huna hbuf
      · exact hDue.fin_queued_ready i r0 inc0 hact0 hfin huna hbuf
    · intro i r0 inc0 hact_i hft0 hnss hbuf heq
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.unsent_progress hft0 hnss hbuf heq
      · rcases hDue.unsent_progress i r0 inc0 hact0 hft0 hnss hbuf heq with hrd | hp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
    · intro i r0 hs0 hrst_ne
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.pending_reset_tracked hrst_ne
      · exact hDue.pending_reset_tracked i r0 hs hrst_ne
    · intro i r0 inc0 hact_i hnot_np
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.pending_report_pullable hnot_np
      · obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0 hact0 hnot_np
        exact ⟨h1, by simp [hs'_rep, h2]⟩
  -- 7. `Allowed` and `Kept`.
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (l ++ es) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro event member time error equal
    rcases List.mem_cons.mp member with same | member
    · rw [same] at equal
      cases equal
    · rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases equal
  have hall_exact : r.Allowed (l ++ es) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs', hR'⟩, ⟨ost, host⟩, ⟨prs, hprs⟩, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hif := iface_rest (receiveBytes := config.receive_bytes) (key := key) hrest
  have hkept' : Kept r tcpReading (l ++ es) (h ++ [.below b]) :=
    kept_snoc_arrive_burst hrel.kept b nm inc.pair x m hb hif.1 hif.2.1 hif.2.2.1 hif.2.2.2
      hall_exact
  -- 8. `OnTime`.
  have hot' : OnTime r l es t t := by
    intro hrec
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR' hRows'
      hsub_old hle_l (by rw [hlat']) ?_ ?_ unmatched
    · intro i r0 inc0 hact_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨hne_i, hact0⟩
      · subst i; subst r0; subst inc0
        right
        rw [hrec_id']
        exact hack' hrec
      · left
        exact ⟨hcs'_other _ (hother_id_ne i r0 hne_i), hact0.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', hst'_cl, hrec_id', hmatch'⟩ hno
        · rw [hcs'_other nm0 heq] at hinc0; exact hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, _, _, _, hm0⟩
        have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
        rw [hm0.not_ended] at hend_t; cases hend_t
      exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩
  have noWireReceive : NoWireClose (toHostLog [procEv nm inc.pair x m]) :=
    NoWireClose.conn (by intro _ equal; cases equal)
  have noWireReceive_nrc : NoRttClearLog (toHostLog [procEv nm inc.pair x m]) :=
    NoRttClearLog.conn (by intro _ equal; cases equal)
  have noOpenReceive : NoActiveOpen (toHostLog [procEv nm inc.pair x m]) :=
    NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)
  have noWireClose : NoWireClose (toHostLog es) :=
    noWireReceive.appendCalls (internalConnEvs_no_wire_close hrest)
  have noWireClose_nrc : NoRttClearLog (toHostLog es) :=
    noWireReceive_nrc.appendCalls (internalConnEvs_no_rtt_cleared hrest)
  have noActiveOpen : NoActiveOpen (toHostLog es) :=
    noOpenReceive.appendCalls (internalConnEvs_no_active_open hrest)
  exact ⟨⟨hkept', hclk', hq', ⟨cs', hR', hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose, hrel.no_rtt_cleared.appendCalls noWireClose_nrc,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot', hRows', hNB', hDue'⟩

theorem arrive_process_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) x.t e)
    (hno_rep : urg = none → ∀ e ∈ rest, ∀ r, e ≠ .queueReport (slotRecordId at_ row) x.t r)
    (hurgent_events : ∀ n, urg = some n →
      (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
        [.queueReport (slotRecordId at_ row) x.t (.urgent n)])
    -- The record's logs after the events:
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)) cs')
    (hcarried' : inc'.carried = inc.carried)
    (hsyns' : TcpProtoSpec.crossingSyns inc'.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hack' : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      AckDeadlinesOkCalls (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
          (slotRecordId at_ row) inc'.agreed inc'.proto ∧
        ∀ idx r, inc'.proto[idx]? = some (.received r) →
          needsAck inc'.agreed (inc'.proto.take idx) r = true →
          r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
          (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
          AckDeferredBelow (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
            (slotRecordId at_ row) r)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    -- The row after the arrival:
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hst'_cl : row'.state ≠ .Closed)
    (hst'_lis : row'.state ≠ .Listen)
    (hnow' : row'.now.val ≤ s'.clock.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrep_row : urg = none → row'.reports.pending = row.reports.pending ∧
      rowPendingReports row' = rowPendingReports row)
    (hurgent_row : ∀ n, urg = some n →
      row'.reports.pending = true ∧ row'.reports.close = row.reports.close ∧
      row'.reports.icmp = row.reports.icmp ∧ row'.reports.r1 = row.reports.r1 ∧
      row'.reports.abandoned = row.reports.abandoned ∧
      row'.reports.urgent = true ∧ row'.reports.urgent_remaining.val = n)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hdtw : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive s.deferred_at row')
    (hok : ProcRowOk mem laws config key s'
      (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc') :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t := by
  intro r t es
  obtain ⟨hrel', hat, hot, -⟩ := arrive_process_step_rel_with
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hxt hb hrest hno_rep hurgent_events hcs'_nm
    hcs'_other hR' hcarried' hsyns' hack' hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn
    hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hgen hends hst'_cl hst'_lis hnow' hdef'
    hrep_row hurgent_row hadv_row hdtw hok
  exact ⟨hrel', hat, hot⟩

#print axioms arrive_process_step_rel_with
#print axioms arrive_process_step_rel

end TcpLayerTopDataGeneralProcHost
