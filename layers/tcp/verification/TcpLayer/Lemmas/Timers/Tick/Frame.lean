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
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Inv.TopInv.RowsInvKeepUnreopened
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickFrame`): one row slot changed, the same log

`rel_of_slot_update`: when the host `s'` differs from `s` only in slot `at_`
(`row` becomes `row'`) and in raised `reports_owed` / `advice_owed`, and no event is
logged, `TcpTopRel` carries over once the new row keeps its record, four-tuple,
bound, state, reopen record, reset, pending reports and deferral, matches every incarnation the old
row matched, and has its slot facts (`SlotInv`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickFrame

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Host `s'` is host `s` with slot `at_` holding `row'`; the owed queue, key, turn,
deferral and clock are unchanged. -/
structure SlotUpdate (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row' : conn.Conn Bf Rn) : Prop where
  clock : s'.clock = s.clock
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  key_eq : s'.key = s.key
  generation : s'.generation = s.generation := by first | rfl | assumption
  turn : s'.turn = s.turn
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row')
  /-- The cookie key: only `set_cookie_key` writes it. -/
  cookies : s'.cookies = s.cookies := by first | rfl | assumption
  cookie_ack_mtu : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption
  device_mtu : s'.device_mtu = s.device_mtu := by first | rfl | assumption

/-- Two hosts that both replaced the same slot of one host differ in that slot alone. -/
theorem SlotUpdate.replaced {s t t' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotUpdate mem s t at_ a) (second : SlotUpdate mem s t' at_ b) : SlotUpdate mem t t' at_ b where
  clock := second.clock.trans first.clock.symm
  owed := second.owed.trans first.owed.symm
  owed_start := second.owed_start.trans first.owed_start.symm
  owed_len := second.owed_len.trans first.owed_len.symm
  key_eq := second.key_eq.trans first.key_eq.symm
  generation := second.generation.trans first.generation.symm
  turn := second.turn.trans first.turn.symm
  deferred_mask := second.deferred_mask.trans first.deferred_mask.symm
  deferred_at := second.deferred_at.trans first.deferred_at.symm
  count := second.count.trans first.count.symm
  other := fun j elsewhere => (second.other j elsewhere).trans (first.other j elsewhere).symm
  at_row := second.at_row
  cookies := second.cookies.trans first.cookies.symm
  cookie_ack_mtu := second.cookie_ack_mtu.trans first.cookie_ack_mtu.symm
  device_mtu := second.device_mtu.trans first.device_mtu.symm

theorem slot_cases {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hup : SlotUpdate mem s s' at_ row') (hslot : SlotSome mem s at_ row) (j : Usize)
    (r : conn.Conn Bf Rn) :
    SlotSome mem s' j r ↔ (j = at_ ∧ r = row') ∨ (j ≠ at_ ∧ SlotSome mem s j r) := by
  obtain ⟨n, hn, hlt, _⟩ := hslot
  constructor
  · rintro ⟨n', hn', hjlt, hr⟩
    rw [hup.count, hn] at hn'; obtain rfl := ok_inj hn'
    by_cases hj : j = at_
    · subst hj; rw [hup.at_row] at hr
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · rw [hup.other j hj] at hr
      exact Or.inr ⟨hj, n, hn, hjlt, hr⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hj, n', hn', hjlt, hr⟩)
    · exact ⟨n, by rw [hup.count]; exact hn, hlt, hup.at_row⟩
    · exact ⟨n', by rw [hup.count]; exact hn', hjlt, by rw [hup.other j hj]; exact hr⟩

theorem slotInv_host_mono {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk clk' : U64} {ro ro' ao ao' : Bool} {i : Usize} {r : conn.Conn Bf Rn}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r) (hclk : clk.val ≤ clk'.val)
    (hro : ro = true → ro' = true) (hao : ao = true → ao' = true) :
    SlotInv laws config key cookieKey deviceMtu cs l clk' ro' ao' i r := by
  have hro' : ro' = false → ro = false := fun h0 => by
    cases hr : ro
    · rfl
    · rw [hro hr] at h0; cases h0
  have hao' : ao' = false → ao = false := fun h0 => by
    cases ha : ao
    · rfl
    · rw [hao ha] at h0; cases h0
  have floor : seq.FAR.val ≤ clk.val + max 1000 r.rtt.rto.val →
      seq.FAR.val ≤ clk'.val + max 1000 r.rtt.rto.val :=
    fun bound => bound.trans (Nat.add_le_add_right hclk _)
  exact
    { h with
      row_now_le := Nat.le_trans h.row_now_le hclk
      row_ecn_hold_clock := h.row_ecn_hold_clock.clock_mono hclk
      row_fresh_isn := h.row_fresh_isn.clock_mono hclk
      persist_at_una := fun inc active => (h.persist_at_una inc active).clock_mono hclk
      owed_conn_replies := fun inc active owed => owedHeld_mono (h.owed_conn_replies inc active owed) hclk
      resend_kept := fun inc active => (h.resend_kept inc active).mono hclk
      active_open_syn_due := fun inc active ss nx =>
        (h.active_open_syn_due inc active ss nx).imp_right fun ⟨flight, armed⟩ =>
          ⟨flight, armed.imp_right floor⟩
      ack_deadline_armed := fun inc idx rx active atRx needs unacked => by
        obtain ⟨closed, listening, synSent, armed⟩ := h.ack_deadline_armed inc idx rx active atRx needs unacked
        refine ⟨closed, listening, synSent, armed.imp_right ?_⟩
        exact fun rest => rest.imp_left fun ⟨owes, deferred, bound⟩ =>
          ⟨owes, deferred, bound.imp_right (fun b => b.trans hclk)⟩
      unacked_rto_armed := fun inc t active outstanding =>
        let ⟨flight, armed⟩ := h.unacked_rto_armed inc t active outstanding
        ⟨flight, armed.imp_right (fun rest => rest.imp_right (fun progress => progress.clock_mono hclk))⟩
      unacked_retransmit_armed := fun inc active flight =>
        (h.unacked_retransmit_armed inc active flight).imp_right
          (fun rest => rest.imp_left (fun progress => progress.clock_mono hclk))
      zwp_armed := fun inc b active wnd nonempty => by
        obtain ⟨idle, backlog⟩ := h.zwp_armed inc b active wnd nonempty
        exact ⟨fun eq => (idle eq).imp_right (fun rest => rest.imp_right (fun tail => tail.imp_right (fun progress => progress.clock_mono hclk))),
          fun lt => (backlog lt).imp_right (fun rest => rest.imp_right (fun progress => progress.clock_mono hclk))⟩
      fin_queued_progress := fun inc active fin =>
        (h.fin_queued_progress inc active fin).imp_right (fun rest =>
          rest.imp_right (fun progress => progress.clock_mono hclk))
      unsent_progress := fun inc active tuple ss payload idle =>
        (h.unsent_progress inc active tuple ss payload idle).imp_right (fun progress =>
          progress.clock_mono hclk)
      reports_owed_sound := fun h0 => h.reports_owed_sound (hro' h0)
      advice_owed_sound := fun h0 => h.advice_owed_sound (hao' h0)
      pending_report_pullable := fun inc ha hnp => by
        obtain ⟨h1, h2⟩ := h.pending_report_pullable inc ha hnp
        exact ⟨h1, hro h2⟩ }

theorem slotInv_host {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk clk' : U64} {ro ro' ao ao' : Bool} {i : Usize} {r : conn.Conn Bf Rn}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r) (hclk : clk' = clk)
    (hro : ro = true → ro' = true) (hao : ao = true → ao' = true) :
    SlotInv laws config key cookieKey deviceMtu cs l clk' ro' ao' i r := by
  exact slotInv_host_mono h (Nat.le_of_eq (congrArg UScalar.val hclk.symm)) hro hao

/-- Match the endpoint fields used by the row's state when updating a slot
under the same record histories. A row may also clear its deferral, and a row
outside SYN-RECEIVED may clear its reopen record. -/
theorem rel_of_slot_update_observed_unreopened {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : HasFourTuple row'.state → row'.ends = row.ends)
    (hport : row'.state = .Listen → row'.ends.local_port = row.ends.local_port)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hrmi : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed s'.advice_owed at_ row')
    (hdtw : ∀ da, TcpLayerTopInv.TimersPast da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast da row' := by dtw_step)
    (hreopen : row'.reopen = row.reopen ∨
      (row'.reopen.from_tw = false ∧ row.state ≠ .SynReceived)) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l h ∧ RowsInv mem laws config key cookieKey deviceMtu s' cs l ∧
      NotBeforeInv deviceMtu mem laws s' cs l ∧ DueInv deviceMtu mem laws s' cs l := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hid : slotRecordId at_ row' = slotRecordId at_ row := by
    unfold slotRecordId; rw [hgen]
  have hcases := slot_cases hup hslot
  have hnw := hnew (slotInv_of_invs hci hq hRows hnb hdue hslot)
  have hall : ∀ j r, SlotSome mem s' j r →
      SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed s'.advice_owed j r := by
    intro j r hs
    rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact hnw
    · exact slotInv_host (slotInv_of_invs hci hq hRows hnb hdue hs0) hup.clock hro hao
  -- Old slot for every new slot, with the facts the frame keeps.
  have hback : ∀ j r, SlotSome mem s' j r →
      ∃ r0, SlotSome mem s j r0 ∧ slotRecordId j r = slotRecordId j r0 ∧
        r.state = r0.state ∧ r.reset = r0.reset ∧
        ((HasFourTuple r.state → r.ends = r0.ends) ∧
          (r.state = .Listen → r.ends.local_port = r0.ends.local_port)) ∧ r.bound = r0.bound ∧
        r.generation = r0.generation ∧
        r.reports.pending = r0.reports.pending ∧ rowPendingReports r = rowPendingReports r0 ∧
        ((r.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
          (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) ∧
        (∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r) r inc) ∧
        (∀ da, TcpLayerTopInv.TimersPast da r0 → r.state ≠ .Closed →
          (r.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val → TcpLayerTopInv.TimersPast da r) := by
    intro j r hs
    rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, hslot, hid, hstate, hreset, ⟨hends, hport⟩, hbound, hgen, hpend, hpendR, hdef,
        fun inc hm => by rw [hid]; exact hrmi inc hm, hdtw⟩
    · exact ⟨r, hs0, rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl, id, fun _ hm => hm,
        fun _ h _ _ _ => h⟩
  have hfwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ r, SlotSome mem s' j r ∧ slotRecordId j r = slotRecordId j r0 ∧
        r.state = r0.state ∧ r.reset = r0.reset ∧ r.generation = r0.generation ∧
        rowPendingReports r = rowPendingReports r0 ∧
        (∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r) r inc) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj
      obtain ⟨_, hn0, _, hr0⟩ := hs0
      obtain ⟨_, hn, _, hr⟩ := hslot
      have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hr))
      subst hreq
      exact ⟨row', (hcases j row').2 (Or.inl ⟨rfl, rfl⟩), hid, hstate, hreset, hgen, hpendR,
        fun inc hm => by rw [hid]; exact hrmi inc hm⟩
    · exact ⟨r0, (hcases j r0).2 (Or.inr ⟨hj, hs0⟩), rfl, rfl, rfl, rfl, rfl, fun _ hm => hm⟩
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l := by
    refine hci.frame [.rows, .cookieSentAt] ?_ ?_
    · clock_same
      case key => exact hup.key_eq
      case cookies => exact hup.cookies
      case cookieAckMtu => exact hup.cookie_ack_mtu
      case deviceMtu => exact hup.device_mtu
      case clock => exact hup.clock
      case clockLe => rw [hup.clock]
      case owed => exact hup.owed
      case owedLen => exact hup.owed_len
      case owedStart => exact hup.owed_start
      case turn => exact hup.turn
      case count => exact hup.count
      case deferredMask => exact hup.deferred_mask
      case deferredAt => exact hup.deferred_at
    · clock_rest
      case row_now_le => exact fun j r hs => (hall j r hs).row_now_le
      case row_ecn_hold_clock => exact fun j r hs => (hall j r hs).row_ecn_hold_clock
      case row_fresh_isn => exact fun j r hs => (hall j r hs).row_fresh_isn
  have hQ' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, h1, h2, h3, h4, h5⟩ := hq.owed_match
        refine ⟨ost, host, by rw [hup.owed_len]; exact h1,
          fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact h2 k hk,
          h3, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hs0, hidr, hrs, hm⟩ := h4 nm entry hmem
          obtain ⟨r, hs, hid', _, hreset', _⟩ := hfwd j r0 hs0
          exact ⟨j, r, ends, sq, tos, hop, tp, tv, te, hs, by rw [hid']; exact hidr,
            by rw [hreset']; exact hrs, hm⟩
        · intro j r ends sq tos hop tp tv te hs hrs
          obtain ⟨r0, hs0, hid', _, hreset', _⟩ := hback j r hs
          rw [hreset'] at hrs
          rw [hid']
          exact h5 j r0 ends sq tos hop tp tv te hs0 hrs
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        obtain ⟨r0, hs0, _, hst', _, _, _, _, _, _, hdef', _⟩ := hback j r hs
        rw [hup.deferred_mask]
        exact hq.deferred_rows_sync ⟨j, r0, hs0, by rw [← hst']; exact hst, hdef' hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, hid', hst', _, _, _, _, _, _, hdef', _⟩ := hback j r hs
        rw [hup.deferred_at, hid']
        exact hq.deferred_row_logged j r0 hs0 (by rw [← hst']; exact hst) (hdef' hbit)
      deferred_timers := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, -, hst', _, _, _, _, _, _, hdef', _, hdtw'⟩ := hback j r hs
        rw [hup.deferred_at]
        exact hdtw' _ (hq.deferred_timers j r0 hs0 (by rw [← hst']; exact hst) (hdef' hbit)) hst hbit
          (hq.put_off_le hci hs0 (by rw [← hst']; exact hst) (hdef' hbit))
      deferred_owed_imp := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.owed_len]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hup.deferred_mask]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at]; exact hq.deferred_at_far hm
      reports_owed_sound := fun h0 j r hs => (hall j r hs).reports_owed_sound h0
      advice_owed_sound := fun h0 j r hs => (hall j r hs).advice_owed_sound h0
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hp2, hp3⟩ := hq.pending_reports_match
        refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rp => ?_⟩
        · obtain ⟨r0, hs0, _, _, _, _, _, _, hp', hpr', _⟩ := hback j r hs
          rw [hp', hpr']; exact hp2 j r0 hs0
        · rw [hp3 nm rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            obtain ⟨r, hs, hid', _, _, _, hpr', _⟩ := hfwd j r0 hs0
            exact ⟨j, r, hs, by rw [hid']; exact hidr, by rw [hpr']; exact hr⟩
          · rintro ⟨j, r, hs, hidr, hr⟩
            obtain ⟨r0, hs0, hid', _, _, _, _, _, _, hpr', _, _⟩ := hback j r hs
            exact ⟨j, r0, hs0, by rw [← hid']; exact hidr, by rw [← hpr']; exact hr⟩ }
  have hnot_owns : ∀ nm inc, ¬ ActiveRowOwns deviceMtu mem laws s' l nm inc →
      ¬ ActiveRowOwns deviceMtu mem laws s l nm inc := by
    rintro nm inc hno ⟨j, r0, hs0, hst0, hidr, hm⟩
    obtain ⟨r, hs, hid', hst', _, _, _, hrm⟩ := hfwd j r0 hs0
    subst hidr
    exact hno ⟨j, r, hs, by rw [hst']; exact hst0, hid', by rw [← hid']; exact hrm inc hm⟩
  have activeBack : ∀ j r inc, ActiveRowInc deviceMtu mem laws s' cs l j r inc →
      ∃ old, ActiveRowInc deviceMtu mem laws s cs l j old inc ∧
        slotRecordId j r = slotRecordId j old ∧
        (r.reopen = old.reopen ∨ (r.reopen.from_tw = false ∧ old.reopen.from_tw = false)) := by
    rintro j r inc ⟨hs, active⟩
    rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · have oldInv := slotInv_of_invs hci hq hRows hnb hdue hslot
      have oldActive := TcpLayerTopTimersTickNow.activeAt_back oldInv hstate hgen active
      refine ⟨row, ⟨hslot, oldActive⟩, hid, ?_⟩
      rcases hreopen with same | ⟨fresh, notSynReceived⟩
      · exact Or.inl same
      · refine Or.inr ⟨fresh, ?_⟩
        cases floor : row.reopen.from_tw
        · rfl
        · exact (notSynReceived (oldInv.reopen_saved_sync inc oldActive floor).1).elim
    · exact ⟨r, ⟨hs0, active⟩, rfl, Or.inl rfl⟩
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs l :=
    hRows.keep_same_history_unreopened (gen := hup.generation)
    { count_ok := by rw [hup.count]; exact hRows.count_ok
      rows := fun j r hs => (hall j r hs).toRowClauses
      reopen_no_syn_data := hRows.reopen_no_syn_data
      listen_start_clean := hRows.listen_start_clean
      all_syns_ws := hRows.all_syns_ws
      slot_wf := fun j r hs => (hall j r hs).slot_wf
      closed_inc_ended := fun nm hnm inc hinc hno =>
        hRows.closed_inc_ended nm hnm inc hinc (hnot_owns nm inc hno)
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, _, hst1, _, he1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, _, he2, _⟩ := hback j r2 hs2
        rw [he1.1 hf1, he2.1 hf2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hf1)
          (by rw [← hst2]; exact hf2)
      reopen_saved_sync := fun j r inc ha => (hall j r ha.1).reopen_saved_sync inc ha.2 } activeBack
  have hnb' : NotBeforeInv deviceMtu mem laws s' cs l :=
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
  have hdue' : DueInv deviceMtu mem laws s' cs l :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha =>
        (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      unacked_retransmit_armed := fun j r inc ha => (hall j r ha.1).unacked_retransmit_armed inc ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      text_kept := fun j r inc ha => (hall j r ha.1).text_kept inc ha.2
      resend_kept := fun j r inc ha => (hall j r ha.1).resend_kept inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha =>
        (hall j r ha.1).pending_report_pullable inc ha.2 }
  exact ⟨
    { hRel with
      clock_inv := hClk'
      host_queue := hQ'
      witness := ⟨cs, hR, hRows', hnb', hdue'⟩ },
    hRows', hnb', hdue'⟩


/-- Match the endpoint fields used by the row's state when updating a slot
under the same record histories. A row may also clear its deferral. -/
theorem rel_of_slot_update_observed_with_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : HasFourTuple row'.state → row'.ends = row.ends)
    (hport : row'.state = .Listen → row'.ends.local_port = row.ends.local_port)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hrmi : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed s'.advice_owed at_ row')
    (hdtw : ∀ da, TcpLayerTopInv.TimersPast da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast da row' := by dtw_step)
    (hreopen : row'.reopen = row.reopen := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l h ∧ RowsInv mem laws config key cookieKey deviceMtu s' cs l ∧
      NotBeforeInv deviceMtu mem laws s' cs l ∧ DueInv deviceMtu mem laws s' cs l := by
  exact rel_of_slot_update_observed_unreopened hRel hR hRows hnb hdue hslot hup hro hao
    hgen hends hport hbound hstate hreset hpend hpendR hdef hrmi hnew hdtw (Or.inl hreopen)

/-- An unchanged log keeps the caller's record histories through the slot update. -/
theorem rel_of_slot_update_with_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrmi : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed s'.advice_owed at_ row')
    (hdtw : ∀ da, TcpLayerTopInv.TimersPast da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast da row' := by dtw_step)
    (hreopen : row'.reopen = row.reopen := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l h ∧ RowsInv mem laws config key cookieKey deviceMtu s' cs l ∧
      NotBeforeInv deviceMtu mem laws s' cs l ∧ DueInv deviceMtu mem laws s' cs l :=
  rel_of_slot_update_observed_with_records hRel hR hRows hnb hdue hslot hup hro hao
    hgen (fun _ => hends) (fun _ => congrArg conn.Ends.local_port hends) hbound hstate hreset
    hpend hpendR (fun h => by rwa [← hdef]) hrmi hnew hdtw hreopen

/-- One slot changes and the host log is unchanged. -/
theorem rel_of_slot_update {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrmi : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cookieKey deviceMtu cs l s'.clock s'.reports_owed s'.advice_owed at_ row')
    (hdtw : ∀ da, TcpLayerTopInv.TimersPast da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast da row' := by dtw_step)
    (hreopen : row'.reopen = row.reopen := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l h := by
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := hRel.witness
  exact (rel_of_slot_update_with_records hRel hR hRows hnb hdue hslot hup hro hao
    hgen hends hbound hstate hreset hpend hpendR hdef hrmi (hnew cs hR hRows) hdtw hreopen).1

end

end TcpLayerTopTimersTickFrame
