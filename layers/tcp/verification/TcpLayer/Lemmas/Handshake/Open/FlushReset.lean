import RfcFormTcpCalls.PathAndReceive
import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Open.EraseAbort
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeOpen: Tcp.flush_row_reset on a CLOSED row with Reset.Owed -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeStatusSet
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## `step_flush_row_reset_owed`: `Tcp.flush_row_reset` on `Closed` row with `Reset.Owed` -/

/-- A closed incarnation of a log met its ACK deadlines whenever that same log
can still be finished from its own latest time. -/
theorem closed_ack_of_recoverable_latest {rb : Usize} {key : Std.Array U8 32#usize}
    {l' : List (CallsEv Msg)} {cs' : Nat → List (Inc Msg)} {nm : Nat} {c : Inc Msg}
    (hR' : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey))
    (hreop : Uniq.AllReopenClean (cs' nm)) (hls : Uniq.AllListenStartClean (cs' nm))
    (hws : Uniq.SynsWsConsistent c.proto)
    (ht' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta → ta ≤ (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l')
    (hrec' : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Recoverable l' ((tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest l'))
    (hnm : nm ∈ names (toHostLog l')) (hc : c ∈ cs' nm) (hend : ended c.proto = true) :
    AckDeadlinesOkCalls l' nm c.agreed c.proto ∧ FinishedAckOkCalls l' nm c.agreed c.proto := by
  have hack := Uniq.ackDeadlinesOkCalls_of_recoverable hR' ht' hrec' hnm hreop hls hc hws
  obtain ⟨net, -, -, htr⟩ := (hR'.1 nm hnm).2.2.2.2.2.2.2.2 c hc
  exact ⟨hack, TcpLayerTopDataAlign.finishedAckOkCalls_of_ended_ackDeadlines htr.2.2.2.2.1 hend hack⟩

/-- Every host event of `l ++ [.host he]` is no later than that log's latest
time `t`, when the old ones are and `he` is at `t`. -/
theorem host_time_le_latest_snoc {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {he : HostEv Msg} {t : Nat}
    (hold : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hhe : he.time = some t)
    (hlat : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [.host he]) = t) :
    ∀ e ∈ toHostLog (l ++ [.host he]), ∀ ta, e.time = some ta →
      ta ≤ (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [.host he]) := by
  intro e he' ta hta
  rw [hlat]
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  rw [hthl, List.mem_append, List.mem_singleton] at he'
  rcases he' with hmem | rfl
  · exact hold e hmem ta hta
  · rw [hhe] at hta; exact Nat.le_of_eq (Option.some.inj hta).symm

variable {M Bf Rn Rw Ow : Type}

theorem step_flush_row_reset_owed {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e)
    (hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
    let ev_fl : CallsEv Msg := .flushAbort ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId at_ row)
    ∃ s_fl,
      Tcp.flush_row_reset mem { s with clock := eff } at_ = ok s_fl ∧
      s_fl.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_fl.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_fl.rows j =
        if j = at_ then ok (some row_fl) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      SlotSome mem s_fl at_ row_fl ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s_fl (l ++ [ev_fl]) h ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [ev_fl]
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let nm_old := slotRecordId at_ row
  let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
  let ev_fl : CallsEv Msg := .flushAbort t nm_old
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s1.rows at_
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  have ho_eq : o = some row := Option.some.inj (by
    have h1 : o = some row := by
      have : ok o = ok (some row) := ho.symm.trans hrow_s
      exact ok_inj this
    exact congrArg some h1)
  subst ho_eq
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s1.rows at_ row back hmut row_fl
  let s_mid : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row_fl) }
  obtain ⟨s_fl, howe, hf_rows, hf_key, hf_turn, hf_prep, hf_built, hf_rep, hf_adv, hf_dm, hf_da, hf_os,
      hf_cap, -, hf_non⟩ :=
    owe_with_ts_spec laws s_mid hRel.clock_inv.owed_cap_pos hRel.clock_inv.owed_cap_ok
      hRel.clock_inv.owed_start_lt hcap ends (.Reset sq) tos hop ts_p ts_v ts_e
  obtain ⟨hf_len, hf_old_ring, item, hitem_at, hitem_ends, hitem_tos, hitem_hop, hitem_tsp, hitem_tsv, hitem_tse,
      hitem_seq, hitem_ack, hitem_fl⟩ :=
    hf_non (by simp)
  have hflush : Tcp.flush_row_reset mem s1 at_ = ok s_fl := by
    simp only [TcpEffect.Tcp.flush_row_reset_eq]
    rw [hmut, bind_ok, uncurry_apply_pair]
    dsimp only
    rw [hrst, show row.incarnation.state = .Closed from hcl]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact howe
  have hgen_fl : s_fl.generation = s.generation := by rw [TcpLayerGeneration.flush_row_reset_generation hflush]
  have hfl_clk : s_fl.clock = eff := TcpLayerTopHandshakeArriveBase.owe_with_ts_clock howe
  have hcnt_fl : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_fl.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
    rw [hf_rows]; exact hcnt1
  have hrow_fl : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_fl.rows j =
      if j = at_ then ok (some row_fl) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j; rw [hf_rows]; exact hrow1 j
  have hslot_fl : SlotSome mem s_fl at_ row_fl :=
    ⟨n_cnt, hcnt_fl.trans hcnt_s, hat_lt, by rw [hrow_fl at_]; simp⟩
  have hslot_cases : ∀ j rj, SlotSome mem s_fl j rj ↔
      (at_ = j ∧ row_fl = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_fl] at hn; rw [hrow_fl j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · exact hslot_fl
      · exact ⟨n, hcnt_fl.trans hn, hj, by rw [hrow_fl j]; simp [hne, hr]⟩
  have hthl : toHostLog (l ++ [ev_fl]) = toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog, ev_fl]
  have hrep_eq : pendingReports (l ++ [ev_fl]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> rfl
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev_fl]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev_fl]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  obtain ⟨ost, host_eq, host_len, host_ring, host_nd, host_ab1, host_ab2⟩ := hRel.host_queue.owed_match
  obtain ⟨entry, hentry_mem, hentry_match⟩ := host_ab2 at_ row ends sq tos hop ts_p ts_v ts_e hslot hrst
  have hfind_ab : ost.aborts.find? (fun p => p.1 == nm_old) = some (nm_old, entry) :=
    find?_of_mem_nodup ost.aborts nm_old entry host_nd hentry_mem
  let ost' : OwedState := { replies := ost.replies ++ [entry], aborts := eraseFirstAbort nm_old ost.aborts }
  have host'_eq : owedState (l ++ [ev_fl]) = some ost' := by
    unfold owedState; rw [owedFrom_append]
    unfold owedState at host_eq
    rw [host_eq, Option.bind_some]
    simp [owedFrom, HostCalls.owedStep, ev_fl, hfind_ab, ost']
  have hitem_mss : item.syn_mss = 0#u16 :=
    owe_with_ts_item_syn_mss laws (s := s_mid) hRel.clock_inv.owed_cap_pos hRel.clock_inv.owed_cap_ok
      hRel.clock_inv.owed_start_lt hcap howe (by simp) hitem_at
  have hitem_eq : item = abortResetOwed ends sq tos hop ts_p ts_v ts_e := by
    cases item
    simp only [abortResetOwed, Owed.mk.injEq]
    exact ⟨hitem_ends, hitem_seq, hitem_ack, hitem_fl, hitem_mss, hitem_tos, hitem_hop, hitem_tsp, hitem_tsv,
      hitem_tse⟩
  have hKept' : Kept r tcpReading (l ++ [ev_fl]) h := by
    obtain ⟨ha1, _, ha3, -⟩ := hRel.kept.allowed
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    have kup : List.Forall₂ tcpReading.up (ups h) (l.flatMap CallsEv.up) := hRel.kept.up
    have kdn : List.Forall₂ tcpReading.down (downs h) (l.flatMap CallsEv.down) := hRel.kept.down
    refine ⟨⟨by rwa [hthl], by rw [host'_eq]; exact ⟨ost', rfl⟩, by rwa [hrep_eq], hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev_fl]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hRel.kept.allowed.2.2.2.2.2.2 (by simp [ev_fl, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev_fl]).flatMap CallsEv.below = tookBelow tcpReading [] h
      rw [List.flatMap_append, kb]; simp [ev_fl, CallsEv.below]
    · show (l ++ [ev_fl]).flatMap CallsEv.above = tookAbove tcpReading [] h
      rw [List.flatMap_append, ka]; simp [ev_fl, CallsEv.above]
    · show List.Forall₂ tcpReading.up (ups h) ((l ++ [ev_fl]).flatMap CallsEv.up)
      rw [List.flatMap_append]; simpa [ev_fl, CallsEv.up] using kup
    · show List.Forall₂ tcpReading.down (downs h) ((l ++ [ev_fl]).flatMap CallsEv.down)
      rw [List.flatMap_append]; simpa [ev_fl, CallsEv.down] using kdn
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s_fl cs (l ++ [ev_fl]) j rj c0 →
      j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0 := by
    rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · exact False.elim (hne rfl)
    · exact ⟨hja, hsj, hne, hlast, rowMatchesInc_of_toHostLog_eq hthl.symm hrm0⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns deviceMtu mem laws s l n c0 →
      ActiveRowOwns deviceMtu mem laws s_fl (l ++ [ev_fl]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hrm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j
      obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid,
      rowMatchesInc_of_toHostLog_eq hthl hrm0⟩
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s_fl cs (l ++ [ev_fl]) := by
    refine
        (hrows.keep_of_host_append (suffix := []) (gen := hgen_fl) (fun n hmem => by
            rw [hthl] at hmem
            exact hmem)
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_fl.trans h1, h2⟩
          rows := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact
                { (hrows.rows at_ row hslot) with
                  cold_mask_sound := by
                      exact ⟨by simpa [row_fl, coldTx, hcl] using (hrows.cold_mask_sound at_ row hslot).1,
                        by simpa [row_fl, coldRx, hcl] using (hrows.cold_mask_sound at_ row hslot).2⟩
                  live_no_reset := fun hne => by
                      exact False.elim (hne rfl)
                  live_no_close_report := fun hne => by
                      exact False.elim (hne rfl)
                  est_fin_none := fun established => by
                      cases established
                  est_recv_fin := fun established => by
                      cases established
                  closed_fin_none := fun _ => (hrows.rows at_ row hslot).closed_fin_none hcl
                  syn_una_iss_sync := fun hft => by
                      exact False.elim hft
                  ts_offset_sync := fun hft => by
                      exact False.elim hft
                  receive_shift_sync := fun hft => by
                      exact False.elim hft
                  pre_sync_clean := by
                      exact ⟨fun _ => (hrows.pre_sync_clean at_ row hslot).1 hcl,
                        (fun h => by cases h), (fun h => by cases h)⟩
                  send_max_le_buf := fun hft => by
                      exact False.elim hft }
            · exact hrows.rows j rj hsj
          reopen_no_syn_data := fun n hn => hrows.reopen_no_syn_data n (by rwa [hthl] at hn)
          all_syns_ws := fun n hn => hrows.all_syns_ws n (by rwa [hthl] at hn)
          listen_start_clean := fun n hn => hrows.listen_start_clean n (by rwa [hthl] at hn)
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hwf := hrows.slot_wf at_ row hslot
              have hcl_old := hwf.closed hcl
              exact { hwf with
                  closed := (fun _ => ⟨rfl, hcl_old.2.1, hcl_old.2.2⟩)
                  listener := (fun h => by cases h)
                  listener_empty := (fun h => by cases h)
                  connected := (fun h => False.elim h) }
            · have hwf := hrows.slot_wf j rj hsj
              refine { hwf with
                  listener := ?_
                  connected := ?_ }
              · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.listener hl
                exact ⟨hw, c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩
              · intro hft
                rcases hwf.connected hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n (by rwa [hthl] at hn) c0 hc0
              (fun ho => hnot_own (hown_mpr n c0 ho))
            refine ⟨hend, hrest, fun hrec' => ?_⟩
            have hrec_old : r.Recoverable l (r.latest l) := by
              obtain ⟨tail, hown_t, hfrom_t, hfin_t⟩ := hrec'
              refine ⟨ev_fl :: tail, fun e he => ?_, fun e he ta hta => ?_, ?_⟩
              · rcases List.mem_cons.mp he with rfl | hr
                · exact ⟨rfl, rfl⟩
                · exact hown_t e hr
              · rcases List.mem_cons.mp he with rfl | hr
                · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at hta
                  subst hta; exact ht_ge
                · exact Nat.le_trans ht_ge (by rw [← hlat_eq]; exact hfrom_t e hr ta hta)
              · simpa [List.append_assoc] using hfin_t
            obtain ⟨h1, h2⟩ := hack hrec_old
            exact ⟨ackDeadlinesOkCalls_append_left h1, finishedAckOkCalls_append_left h2⟩
          unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
            · exact False.elim hft1
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · exact False.elim hft2
              · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
          reopen_saved_sync := fun j rj c0 ha => hrows.reopen_saved_sync j rj c0 (hact_cases j rj c0 ha).2 }
        (fun j rj c0 ha => ⟨rj, (hact_cases j rj c0 ha).2, rfl, rfl⟩)
        (by rw [hthl, List.append_nil]) (fun _ _ _ gone => nomatch gone))
  have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s_fl (l ++ [ev_fl]) h := by
    refine
      { kept := hKept'
        only_logged := hthl.symm ▸ hRel.only_logged
        opened := hthl.symm ▸ hRel.opened
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock, .owed, .owedLen, .rows] ?_ ?_
          · clock_same
            case clockLe => rw [hfl_clk]; exact hclk_le
            case cookies =>
              obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
              rfl
            case cookieSentAt =>
              obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
              rfl
            case cookieAckMtu =>
              obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
              rfl
            case deviceMtu =>
              obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
              rfl
          · clock_rest
            case clock_lt_far => rw [hfl_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
            case owed_cap_pos => rw [hf_cap]; exact hRel.clock_inv.owed_cap_pos
            case owed_cap_ok => rw [hf_cap]; exact hRel.clock_inv.owed_cap_ok
            case owed_start_lt => rw [hf_cap, hf_os]; exact hRel.clock_inv.owed_start_lt
            case non_decreasing => exact hnd'
            case clock_eq => rw [hfl_clk]; exact hclk_eq
            case host_time_le =>
              intro e he ta hta
              rw [hthl] at he; rw [hfl_clk]
              exact Nat.le_trans (hRel.clock_inv.host_time_le e he ta hta) hclk_le
            case owed_len_le => rw [hf_cap, hf_len]; dsimp only [s_mid, s1]; omega
            case row_now_le =>
              intro j rj hsj
              rw [hfl_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
            case row_ecn_hold_clock =>
              intro j rj hsj
              rw [hfl_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact fun four => False.elim four
              · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
            case row_fresh_isn =>
              intro j rj hsj
              rw [hfl_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact FreshIsnClock.of_no_four fun four => four
              · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le
        host_queue :=
          { owed_match := by
              refine ⟨ost', host'_eq, by simp [ost', host_len, hf_len, s_mid, s1], ?_,
                nodup_eraseFirstAbort ost.aborts nm_old host_nd, ?_, ?_⟩
              · intro k hk
                rw [hf_len] at hk; dsimp only [s_mid, s1] at hk
                rw [hf_cap, hf_os]
                by_cases hlt : k < s.owed_len.val
                · obtain ⟨it, en, hit, hen, hmat⟩ := host_ring k hlt
                  refine ⟨it, en, ?_, ?_, hmat⟩
                  · rw [hf_old_ring k hlt]; exact hit
                  · simp only [ost']; rw [List.getElem?_append_left (by omega)]; exact hen
                · have hkeq : k = s.owed_len.val := by omega
                  subst k
                  refine ⟨item, entry, hitem_at, ?_, hitem_eq ▸ hentry_match⟩
                  simp only [ost']
                  rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
              · intro nm1 en1 hmem
                obtain ⟨hmem_old, hne_nm⟩ := (mem_eraseFirstAbort_iff ost.aborts nm_old host_nd (nm1, en1)).mp hmem
                obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat'⟩ := host_ab1 nm1 en1 hmem_old
                have hja : j ≠ at_ := by
                  intro heq; subst j
                  obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2)
                  exact hne_nm (hid.symm.trans rfl)
                exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩),
                  hid, hrst', hmat'⟩
              · intro j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
                · cases hrst'
                · obtain ⟨en', hen', hmat'⟩ := host_ab2 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
                  have hne_nm : slotRecordId j rj ≠ nm_old := fun heq =>
                    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
                  exact ⟨en', (mem_eraseFirstAbort_iff ost.aborts nm_old host_nd _).mpr ⟨hen', hne_nm⟩, hmat'⟩
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              rw [hf_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hne rfl)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hne rfl)
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_tw_live := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hne rfl)
              · deferred_tw (hRel.host_queue.deferred_tw_live j rj hsj hne hcd)
            deferred_owed_imp := fun _ => by rw [hf_len]; dsimp only [s_mid, s1]; omega
            deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) at_ row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) at_ row hslot
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) j rj hsj
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · exact h2 at_ row hslot
                · exact h2 j rj hsj
              · rw [h3 nm1 r1]; constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hja : j = at_
                  · subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                    obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨at_, row_fl, hslot_fl, hid, hrp⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · exact ⟨at_, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ⟨cs, by rwa [hthl], hrows', ?_, ?_⟩ }
    · refine
        { rto_floor := fun j rj c0 ha => hnb.rto_floor j rj c0 (hact_cases j rj c0 ha).2
          persist_floor := fun j rj c0 ha => hnb.persist_floor j rj c0 (hact_cases j rj c0 ha).2
          persist_at_una := fun j rj c0 ha => by
            rw [hfl_clk]
            exact (hnb.persist_at_una j rj c0 (hact_cases j rj c0 ha).2).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha => hnb.time_wait_exact j rj c0 (hact_cases j rj c0 ha).2
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hnb.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hcl])
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have := hnb.user_timeout_valid at_ row hslot hne; rw [hcl] at this; exact False.elim this.2.1
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have h0 := hnb.idle_positive_and_eligible at_ row hslot hid
              simpa [row_fl, IdleEligibleOrUserTimeoutActive, hcl] using h0
            · exact hnb.idle_positive_and_eligible j rj hsj hid
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have h0 := hnb.idle_deadlines_exact at_ row hslot
              simpa [row_fl, keepAliveDeadline, userTimeoutDeadline, KaOwedDue, TcpEffect.KeepAliveEligible, hcl] using h0
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hnb.rtt_min_floor at_ row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hnb.timers_wake_eq at_ row hslot
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha hne =>
            owedHeld_mono (hdue.owed_conn_replies j rj c0 (hact_cases j rj c0 ha).2 hne)
              (by rw [hfl_clk]; exact hclk_le)
          active_open_syn_due := fun j rj c0 ha hss hnx =>
            (hdue.active_open_syn_due j rj c0 (hact_cases j rj c0 ha).2 hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hfl_clk]; omega)⟩)
          fin_queued_ready := fun j rj c0 ha => hdue.fin_queued_ready j rj c0 (hact_cases j rj c0 ha).2
          text_kept := fun j rj c0 ha => hdue.text_kept j rj c0 (hact_cases j rj c0 ha).2
          resend_kept := fun j rj c0 ha => (hdue.resend_kept j rj c0 (hact_cases j rj c0 ha).2).mono (by rw [hfl_clk]; exact hclk_le)
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx (hact_cases j rj c0 ha).2 hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b, by rw [hfl_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
            · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 (hact_cases j rj c0 ha).2 heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by rw [hfl_clk]; exact d3.clock_mono (by omega)))
          unacked_retransmit_armed := fun j rj c0 ha hlt => by
            rcases hdue.unacked_retransmit_armed j rj c0 (hact_cases j rj c0 ha).2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl (by rw [hfl_clk]; exact d2.clock_mono (by omega)))
            · exact Or.inr (Or.inr d3)
          zwp_armed := fun j rj c0 b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b (hact_cases j rj c0 ha).2 hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with d1 | d2 | hrt_zwp | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (by rw [hfl_clk]; exact d3.clock_mono (by omega))))
            · rcases h2 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by rw [hfl_clk]; exact d3.clock_mono (by omega)))
          window_waits := fun j rj c0 ha => hdue.window_waits j rj c0 (hact_cases j rj c0 ha).2
          fin_queued_progress := fun j rj c0 ha hq => by
            rcases hdue.fin_queued_progress j rj c0 (hact_cases j rj c0 ha).2 hq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by rw [hfl_clk]; omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rcases hdue.unsent_progress j rj c0 (hact_cases j rj c0 ha).2 hft hns hpos hum with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by rw [hfl_clk]; omega))
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr rfl)
            · exact hdue.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rw [hf_rep]; exact hdue.pending_report_pullable j rj c0 (hact_cases j rj c0 ha).2 hnp }
  have hOT : OnTime r l [ev_fl] t t :=
    TcpLayerTopRecoverable.onTime_of_rel_same_host hRel.clock_inv hRel'.clock_inv hRel'.host_queue
      hreads hrows hrows' hthl
      (by rw [hRel.clock_inv.clock_eq]; exact ht_ge)
      (by rw [hfl_clk, hclk_eq, hlat_eq])
      hRel'.kept.allowed.2.2.2.2.1
  exact ⟨s_fl, hflush, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel', hOT⟩

end TcpLayerTopHandshakeOpen
