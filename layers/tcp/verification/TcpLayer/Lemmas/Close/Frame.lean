import TcpLayer.Lemmas.Data.RelOnTime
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
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 3 (close): the invariant across a step that only moves clocks

A host call refused for a stale name changes the host only by moving the
host clock forward (`step_clock`) and, on the slot it names, the row's
clock (`row.now`). Its log only gains events no host reading sees. This
file shows `TcpTopRel` survives every such step (`frame`): the state step
is `Step` (rows `Bumped`), the log step is `LogStep`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseFrame

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- `r'` is the row `r` with its clock moved forward, to at most `c`. -/
def Bumped {Bf Rn : Type} (c : Nat) (r r' : conn.Conn Bf Rn) : Prop :=
  r' = { r with now := r'.now } ∧ r.now.val ≤ r'.now.val ∧ r'.now.val ≤ c

theorem bumped_cases {Bf Rn : Type} {c : Nat} {r r' : conn.Conn Bf Rn} (h : Bumped c r r') :
    ∃ x : U64, r' = { r with now := x } ∧ r.now.val ≤ x.val ∧ x.val ≤ c :=
  ⟨r'.now, h.1, h.2.1, h.2.2⟩

variable {M Bf Rn Rw Ow : Type}

/-- A state step that moves only the host clock (forward) and the rows'
clocks (`Bumped`). -/
structure Step (mem : memory.Memory M Bf Rn Rw Ow)
    (s s' : Tcp M Bf Rn Rw Ow) : Prop where
  key : s'.key = s.key
  owed : s'.owed = s.owed
  owed_len : s'.owed_len = s.owed_len
  owed_start : s'.owed_start = s.owed_start
  turn : s'.turn = s.turn
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  reports_owed : s'.reports_owed = s.reports_owed
  advice_owed : s'.advice_owed = s.advice_owed
  generation : s'.generation = s.generation := by first | rfl | assumption
  cookies : s'.cookies = s.cookies := by first | rfl | assumption
  cookie_ack_mtu : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption
  device_mtu : s'.device_mtu = s.device_mtu := by first | rfl | assumption
  clock_le : s.clock.val ≤ s'.clock.val
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  back : ∀ j r', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some r') →
    ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) ∧
      Bumped s'.clock.val r r'
  fwd : ∀ j r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) →
    ∃ r', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j = ok (some r') ∧
      Bumped s'.clock.val r r'

/-- A log step that adds nothing any host reading sees. -/
structure LogStep (l l' : List (CallsEv Msg)) :
    Prop where
  host : toHostLog l' = toHostLog l
  owed : owedState l' = owedState l
  reports : pendingReports l' = pendingReports l
  sub : ∀ t nm, CallsEv.deferred t nm ∈ l → CallsEv.deferred t nm ∈ l'
  nd : NonDecreasing l'
  dated : ArrivalsDated l → ArrivalsDated l'

section rows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {s s' : Tcp M Bf Rn Rw Ow}

theorem slot_back (hs : Step mem s s') {i : Usize} {r' : conn.Conn Bf Rn}
    (h : SlotSome mem s' i r') : ∃ r, SlotSome mem s i r ∧ Bumped s'.clock.val r r' := by
  obtain ⟨n, hn, hi, hr⟩ := h
  obtain ⟨r, hr0, hb⟩ := hs.back i r' hr
  exact ⟨r, ⟨n, by rw [← hs.count]; exact hn, hi, hr0⟩, hb⟩

theorem slot_fwd (hs : Step mem s s') {i : Usize} {r : conn.Conn Bf Rn}
    (h : SlotSome mem s i r) : ∃ r', SlotSome mem s' i r' ∧ Bumped s'.clock.val r r' := by
  obtain ⟨n, hn, hi, hr⟩ := h
  obtain ⟨r', hr0, hb⟩ := hs.fwd i r hr
  exact ⟨r', ⟨n, by rw [hs.count]; exact hn, hi, hr0⟩, hb⟩

end rows

/-! ## `RowMatchesInc` and the row's `slot_wf` do not read the row's clock -/

section rmi

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem rmi_now {l l' : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hl : toHostLog l' = toHostLog l) (x : U64)
    (hx : r.now.val ≤ x.val) :
    RowMatchesInc deviceMtu lwB lwE l' nm { r with now := x } inc :=
  { h with
    in_names := by rw [hl]; exact h.in_names
    sent_le_now := fun t ht => by
      rw [h.sent_le_now t (Nat.le_trans hx ht), h.sent_le_now x.val hx]
    listen_sync := by rw [hl]; exact h.listen_sync
    passive_binding_sync := by rw [hl]; exact h.passive_binding_sync
    syn_recv_listen_carried := by rw [hl]; exact h.syn_recv_listen_carried
    ka_owed_rxs_due := fun live owed flight probes rx member =>
      (h.ka_owed_rxs_due live owed flight probes rx member).trans hx
    ts_sync := fun hft hst => by
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.ts_sync hft hst
      exact ⟨t1, t2, Nat.le_trans t3 hx, t4, t5, t6, fun tc htc => by
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := t7 tc htc
        exact ⟨c1, c2, c3, fun hinv => by
          change tsIdleLimitMs < x.val - r.recv_cold.ts_recent_at.val
          exact Nat.lt_of_lt_of_le (c4 hinv) (Nat.sub_le_sub_right hx _), c5, c6⟩⟩ }

end rmi

section frame

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (laws : TcpStorageLaws mem) (config : memory.Config)

/-- The `slot_wf` clause of `RowsInv` at one row. -/
def SlotWf (deviceMtu : Aeneas.Std.U32) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (i : Usize)
    (row : conn.Conn Bf Rn) : Prop :=
  RowSlotWf deviceMtu laws config (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row

theorem slotWf_now {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {x : U64} (h : SlotWf laws config deviceMtu cs l i r)
    (hl : toHostLog l' = toHostLog l) (hx : r.now.val ≤ x.val) :
    SlotWf laws config deviceMtu cs l' i { r with now := x } := by
  have a15 := h.listener
  have a16 := h.connected
  refine { h with
      listener := ?_
      connected := ?_ }
  · intro hst
    obtain ⟨w, inc, h1, h2, h3⟩ := a15 hst
    exact ⟨w, inc, h1, rmi_now h2 hl x hx, h3⟩
  · intro hf
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, inc, h1, h2, h3⟩ := a16 hf
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b14b, b15, b16, b17, b18,
      b19, Nat.le_trans b20 hx, Nat.le_trans b20b hx, Nat.le_trans b21 hx, Nat.le_trans b22 hx,
      b23, b24, b25, b26, b27.imp id (fun h0 => Nat.le_trans h0 hx),
      inc, h1, rmi_now h2 hl x hx, h3⟩

variable {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}

theorem activeRowInc_back {key : Std.Array U8 32#usize}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hs : Step mem s s')
    {i : Usize} {r' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ActiveRowInc deviceMtu mem laws s' cs l' i r' inc) :
    ∃ r x, r' = { r with now := x } ∧ r.now.val ≤ x.val ∧ ActiveRowInc deviceMtu mem laws s cs l i r inc := by
  obtain ⟨hsl, hst, hlast, _⟩ := h
  obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
  obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
  have hwf := hrows.slot_wf i r hsl0
  have hlast0_eq : slotRecordId i { r with now := x } = slotRecordId i r := rfl
  rw [hlast0_eq] at hlast
  by_cases hst_l : r.state = conn.State.Listen
  · obtain ⟨-, inc0, hlast0, hm0, -⟩ := hwf.listener hst_l
    rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
    exact ⟨r, x, rfl, hx, hsl0, hst, hlast, hm0⟩
  · have hft : HasFourTuple r.state := by
      cases h0 : r.state <;> simp_all [HasFourTuple]
    obtain ⟨_, hlast0, hm0, -⟩ := (hwf.connected hft).matched
    rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
    exact ⟨r, x, rfl, hx, hsl0, hst, hlast, hm0⟩

/-- `TcpTopRel` survives a step that moves only clocks and adds only events
no host reading sees; the witness `cs` reads the grown log. -/
theorem frame_with {key : Std.Array U8 32#usize} {h h' : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hs : Step mem s s')
    (hl : LogStep l l')
    (hlat : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l')
    (hfar : s'.clock.val < seq.FAR.val)
    (hk : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l' h') :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs l' ∧ NotBeforeInv deviceMtu mem laws s' cs l' ∧
      DueInv deviceMtu mem laws s' cs l' := by
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  have postClock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l' := by
    refine hc.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case key => exact hs.key
      case cookies => exact hs.cookies
      case cookieAckMtu => exact hs.cookie_ack_mtu
      case deviceMtu => exact hs.device_mtu
      case clockLe => exact hs.clock_le
      case owed => exact hs.owed
      case owedLen => exact hs.owed_len
      case owedStart => exact hs.owed_start
      case turn => exact hs.turn
      case count => exact hs.count
      case deferredMask => exact hs.deferred_mask
      case deferredAt => exact hs.deferred_at
      case resets => exact hl.dated
    · clock_rest
      case clock_lt_far => exact hfar
      case non_decreasing => exact hl.nd
      case clock_eq => exact hlat
      case host_time_le =>
        rw [hl.host]
        intro e he ta ht
        exact Nat.le_trans (hc.host_time_le e he ta ht) hs.clock_le
      case row_now_le =>
        intro i r' hsl
        obtain ⟨_, _, hb⟩ := slot_back hs hsl
        exact hb.2.2
      case row_ecn_hold_clock =>
        intro i r' hsl
        obtain ⟨row, previous, stepped⟩ := slot_back hs hsl
        rw [stepped.1]
        exact (hc.row_ecn_hold_clock i row previous).of_frame rfl id rfl hs.clock_le
          (now := stepped.2.1)
      case row_fresh_isn =>
        intro i r' hsl
        obtain ⟨row, previous, stepped⟩ := slot_back hs hsl
        rw [stepped.1]
        exact (hc.row_fresh_isn i row previous).clock_mono hs.clock_le
  have postReads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') cs (tcpCookieTags cookieKey) := hl.host.symm ▸ hreads
  refine
    ⟨{ kept := hk, clock_inv := postClock, host_queue := ?_, witness := ⟨cs, postReads, ?w2, ?w3, ?w4⟩,
       only_logged := hl.host.symm ▸ hrel.only_logged
       opened := hl.host.symm ▸ hrel.opened }, postReads, ?w2, ?w3, ?w4⟩
  · -- HostQueueInv
    obtain ⟨ost, ho, hlen, hk1, hnd, hab1, hab2⟩ := hq.owed_match
    obtain ⟨prs, hp, hpnd, hp1, hp2⟩ := hq.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [hl.owed]; exact ho, by rw [hs.owed_len]; exact hlen,
          by rw [hs.owed_len, hs.owed_start, hs.owed]; exact hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_
        deferred_row_logged := ?_, deferred_tw_live := ?_
        deferred_owed_imp := by rw [hs.deferred_mask, hs.owed_len]; exact hq.deferred_owed_imp
        deferred_mask_bits := by rw [hs.deferred_mask]; exact hq.deferred_mask_bits
        deferred_at_far := by rw [hs.deferred_mask, hs.deferred_at]; exact hq.deferred_at_far
        reports_owed_sound := ?_
        advice_owed_sound := ?_
        pending_reports_match := ⟨prs, by rw [hl.reports]; exact hp, hpnd, ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨i, r, ends, seqNo, tos, hop, tsp, tsv, tse, hsl, hid, hre, hm⟩ := hab1 nm entry hmem
      obtain ⟨r', hsl', hb⟩ := slot_fwd hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact ⟨i, _, ends, seqNo, tos, hop, tsp, tsv, tse, hsl', hid, hre, hm⟩
    · intro i r' ends seqNo tos hop tsp tsv tse hsl hre
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hab2 i r ends seqNo tos hop tsp tsv tse hsl0 hre
    · rintro ⟨i, r', hsl, hst, hcold⟩
      rw [hs.deferred_mask]
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hq.deferred_rows_sync ⟨i, r, hsl0, hst, hcold⟩
    · intro i r' hsl hst hcold
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      rw [hs.deferred_at]
      exact hl.sub _ _ (hq.deferred_row_logged i r hsl0 hst hcold)
    · intro i r' hsl hst hcold
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      rw [hs.deferred_at]
      exact hq.deferred_tw_live i r hsl0 hst hcold
    · intro hro i r' hsl
      rw [hs.reports_owed] at hro
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hq.reports_owed_sound hro i r hsl0
    · intro hao i r' hsl
      rw [hs.advice_owed] at hao
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hq.advice_owed_sound hao i r hsl0
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hp1 i r hsl0
    · intro nm rr
      rw [hp2]
      constructor
      · rintro ⟨i, r, hsl, hid, hin⟩
        obtain ⟨r', hsl', hb⟩ := slot_fwd hs hsl
        obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
        exact ⟨i, _, hsl', hid, hin⟩
      · rintro ⟨i, r', hsl, hid, hin⟩
        obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
        obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
        exact ⟨i, r, hsl0, hid, hin⟩
  · -- RowsInv
    refine hrows.keep_of_host_append (suffix := []) (fun _ hnm => by rwa [hl.host] at hnm)
      { count_ok := ?_
        rows := ?_
        reopen_no_syn_data := by rw [hl.host]; exact hrows.reopen_no_syn_data
        all_syns_ws := by rw [hl.host]; exact hrows.all_syns_ws
        listen_start_clean := by rw [hl.host]; exact hrows.listen_start_clean
        slot_wf := ?_
        closed_inc_ended := ?_
        unique_tcb := ?_
        reopen_saved_sync := ?_ }
      ?_ (by simpa only [List.append_nil] using hl.host)
      (fun _ _ _ absent => nomatch absent) hs.generation
    · obtain ⟨n, hn, hle⟩ := hrows.count_ok
      exact ⟨n, by rw [hs.count]; exact hn, hle⟩
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact (hrows.rows i r hsl0).of_reads rfl
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
      have h0 : SlotWf laws config deviceMtu cs l i r := hrows.slot_wf i r hsl0
      exact slotWf_now laws config h0 hl.host hx
    · intro nm hnm inc hinc hnot
      have before : nm ∈ names (toHostLog l) := hl.host ▸ hnm
      obtain ⟨hend, terminal, _⟩ :=
        hrows.closed_inc_ended nm before inc hinc (by
          rintro ⟨i, r, hsl, hst, hid, hm⟩
          obtain ⟨r', hsl', hb⟩ := slot_fwd hs hsl
          obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
          exact hnot ⟨i, _, hsl', hst, hid, rmi_now hm hl.host x hx⟩)
      refine ⟨hend, terminal, ?_⟩
      exact TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv postClock postReads
        (by rw [hl.host]; exact hrows.reopen_no_syn_data)
        (fun n member inc memberInc => hrows.listen_start_clean n (hl.host ▸ member) inc memberInc)
        hnm hinc hend
    · intro i j r1' r2' hij hs1 hs2 hf1 hf2
      obtain ⟨r1, hs10, hb1⟩ := slot_back hs hs1
      obtain ⟨x1, rfl, -, -⟩ := bumped_cases hb1
      obtain ⟨r2, hs20, hb2⟩ := slot_back hs hs2
      obtain ⟨x2, rfl, -, -⟩ := bumped_cases hb2
      exact hrows.unique_tcb i j r1 r2 hij hs10 hs20 hf1 hf2
    · intro i r' inc ha inherited
      obtain ⟨r, _, rfl, _, before⟩ := activeRowInc_back laws config hrows hs ha
      exact hrows.reopen_saved_sync i r inc before inherited
    · intro i r' inc active
      obtain ⟨r, _, rfl, _, before⟩ := activeRowInc_back laws config hrows hs active
      exact ⟨r, before, rfl, rfl⟩
  · -- NotBeforeInv
    refine
      { rto_floor := ?_
        persist_floor := ?_
        persist_at_una := fun i r' inc ha => by
          obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
          exact (hnb.persist_at_una i r inc ha0).clock_mono hs.clock_le
        time_wait_exact := ?_
        time_wait_only := ?_
        user_timeout_valid := ?_
        idle_positive_and_eligible := ?_
        idle_deadlines_exact := ?_
        rtt_min_floor := ?_
        timers_wake_eq := ?_ }
    · intro i r' inc ha hre
      obtain ⟨r, x, rfl, hx, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨t, ht, hle⟩ := hnb.rto_floor i r inc ha0 hre
      exact ⟨t, Nat.le_trans ht hx, hle⟩
    · intro i r' inc ha hre
      obtain ⟨r, x, rfl, hx, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨t, ht, hle⟩ := hnb.persist_floor i r inc ha0 hre
      exact ⟨t, Nat.le_trans ht hx, hle⟩
    · intro i r' inc ha hst
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      exact hnb.time_wait_exact i r inc ha0 hst
    · intro i r' hsl hst
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.time_wait_only i r hsl0 hst
    · intro i r' hsl hst
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.user_timeout_valid i r hsl0 hst
    · intro i r' hsl hid
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
      obtain ⟨hel, t, ht, hlt⟩ := hnb.idle_positive_and_eligible i r hsl0 hid
      exact ⟨hel, t, Nat.le_trans ht hx, hlt⟩
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, hx, -⟩ := bumped_cases hb
      obtain ⟨d1, d2, d3, d4, d5⟩ := hnb.idle_deadlines_exact i r hsl0
      exact ⟨d1, d2, d3, d4, KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl hx⟩
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.rtt_min_floor i r hsl0
    · intro i r' hsl
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hnb.timers_wake_eq i r hsl0
  · -- DueInv
    have hcl := hs.clock_le
    refine
      { owed_conn_replies := ?_
        active_open_syn_due := ?_
        ack_deadline_armed := ?_
        unacked_rto_armed := ?_
        unacked_retransmit_armed := ?_
        zwp_armed := ?_
        window_waits := fun i r' inc ha => by
          obtain ⟨r, x, rfl, later, ha0⟩ := activeRowInc_back laws config hrows hs ha
          exact (hdue.window_waits i r inc ha0).of_frame id (now := later)
        fin_queued_ready := fun i r' inc ha h1 h2 h3 hfree => by
          obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
          exact hdue.fin_queued_ready i r inc ha0 h1 h2 h3 hfree
        text_kept := fun i r' inc ha => by
          obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
          exact (hdue.text_kept i r inc ha0).of_frame id
        resend_kept := fun i r' inc ha => by
          obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
          exact (hdue.resend_kept i r inc ha0).of_frame id hcl
        fin_queued_progress := ?_
        unsent_progress := ?_
        pending_reset_tracked := ?_
        pending_report_pullable := ?_ }
    · intro i r' inc ha hne
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      exact owedHeld_mono (hdue.owed_conn_replies i r inc ha0 hne) hcl
    · intro i r' inc ha hst hnx
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      exact (hdue.active_open_syn_due i r inc ha0 hst hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hcl _))⟩)
    · intro i r' inc idx rx ha hrx hneed hnot
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2, h3, h4⟩ := hdue.ack_deadline_armed i r inc idx rx ha0 hrx hneed hnot
      refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with h4 | ⟨h4a, h4b, h4c⟩ | h4
      · exact Or.inl h4
      · exact Or.inr (Or.inl ⟨h4a, h4b, h4c.imp (ackDeferredBelow_mono hl.sub) (fun h => Nat.le_trans h hcl)⟩)
      · exact Or.inr (Or.inr h4)
    · intro i r' inc t0 ha ht0
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2⟩ := hdue.unacked_rto_armed i r inc t0 ha0 ht0
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (h2.clock_mono hcl))
    · intro i r' inc ha hlt
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      rcases hdue.unacked_retransmit_armed i r inc ha0 hlt with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl (h2.clock_mono hcl))
      · exact Or.inr (Or.inr h2)
    · intro i r' inc b ha hpw hbuf
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2⟩ := hdue.zwp_armed i r inc b ha0 hpw hbuf
      refine ⟨fun he => ?_, fun he => ?_⟩
      · rcases h1 he with h | h | hrt_zwp | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl hrt_zwp))
        · exact Or.inr (Or.inr (Or.inr (h.clock_mono hcl)))
      · rcases h2 he with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (h.clock_mono hcl))
    · intro i r' inc ha hf
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      rcases hdue.fin_queued_progress i r inc ha0 hf with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hcl _))))
    · intro i r' inc ha hft hne hbuf huna
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      rcases hdue.unsent_progress i r inc ha0 hft hne hbuf huna with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hcl _)))
    · intro i r' hsl hre
      obtain ⟨r, hsl0, hb⟩ := slot_back hs hsl
      obtain ⟨x, rfl, -, -⟩ := bumped_cases hb
      exact hdue.pending_reset_tracked i r hsl0 hre
    · intro i r' inc ha hno
      obtain ⟨r, x, rfl, -, ha0⟩ := activeRowInc_back laws config hrows hs ha
      obtain ⟨h1, h2⟩ := hdue.pending_report_pullable i r inc ha0 hno
      exact ⟨h1, by rw [hs.reports_owed]; exact h2⟩

/-- `TcpTopRel` survives a step that moves only clocks and adds only events
no host reading sees. -/
theorem frame {key : Std.Array U8 32#usize} {h h' : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (hs : Step mem s s')
    (hl : LogStep l l')
    (hlat : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l')
    (hfar : s'.clock.val < seq.FAR.val)
    (hk : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l' h') :
    TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' := by
  obtain ⟨cs0, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (frame_with laws config hrel hreads hrows hnb hdue hs hl hlat hfar hk).1

end frame

end TcpLayerTopCloseFrame
