import TcpLayerTopDataArrivePrep
import TcpLayerTopDataReclaimCore
import TcpLayerTopDataRfcHostRx
import TcpLayerTopDataRfcReact
import TcpLayerTopDataRfcLossHost
import TcpProtoSpec.Progress
import TcpLayerTopDataArriveRfcCoreTraces
import TcpLayerTopDataArriveRfcCoreRowMatch

/-! # TcpLayerTopDataArriveRfcCore: the TcpTopRel, At and OnTime step for a non-process open-row arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept TcpLayerTopDataTake
open TcpLayerTopDataUserHelpers TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcHostRx TcpLayerTopDataRelOnTime TcpLayerTopDataAlign
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! ## Master `TcpTopRel` + `At` + `OnTime` step for non-process open-row arrivals -/

theorem incReopens_snoc_last_nonProcess {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Msg)} {last : Inc Msg} {x : Rx} {m : RecvMore}
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hlk : Linked none ((init ++ [last]).map Inc.toConn))
    (hpl : PairsLinked (init ++ [last]))
    (hact : IsNonProcessReply x.d.action)
    (hvalid' : ∀ net, network last.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm last.agreed (last.proto ++ [.received x]))
    (htime_prev : ∀ prev ∈ init, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]) := by
  have hne := isNonProcessReply_ne_process hact
  have hne_tl : x.d.action ≠ .toListen := by rcases hact with h | h <;> simp [h]
  let last' : Inc Msg := { last with own := last.own ++ [.entry (.received x m)] }
  have hproto_eq : last'.proto = last.proto ++ [.received x] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
      proj (entries (last.carried ++ last.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hown_eq : proj (entries last'.own) = proj (entries last.own) ++ [.received x] := by
    show proj (entries (last.own ++ [.entry (.received x m)])) = _
    rw [entries_snoc_entry, proj_snoc_received]
  -- Walk `init` cleanly down to length 0, 1, 2:
  have hwalk : ∀ (before : Option (Conn Msg)) (xs : List (Inc Msg)),
      IncReopens cfgOf secret tolPpm (xs ++ [last]) →
      Linked before ((xs ++ [last]).map Inc.toConn) →
      PairsLinked (xs ++ [last]) →
      (∀ prev ∈ xs, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) →
      IncReopens cfgOf secret tolPpm (xs ++ [last']) := by
    intro before xs
    induction xs generalizing before with
    | nil => intro _ _ _ _; trivial
    | cons a t ih =>
      intro hr hl hp ht
      cases t with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
        refine ⟨fun hs net hnet => ?_, trivial⟩
        have hpair_eq : last.pair = a.pair := by
          rcases hp.1 with h1 | ⟨h1 | h1, _⟩
          · exact h1
          · rw [hs] at h1; cases h1
          · rw [hs] at h1; cases h1
        obtain ⟨hv1, _, ⟨xr, yr, tail, hgl_a, hlast_p, ht_y, hbs_y, har_y⟩, hisn, _, hTie⟩ := hr.1 hs net hnet
        refine ⟨hv1, ?_, ⟨xr, yr, tail ++ [.received x], hgl_a, hlast_p, ?_, hbs_y, har_y⟩, ?_, ?_, hTie⟩
        · rw [hproto_eq]; exact hvalid' net (by rw [hpair_eq]; exact hnet)
        · rw [hproto_eq, ht_y]; simp
        · intro iss hiss
          rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne] at hiss
          exact hisn iss hiss
        · rintro (⟨z, hz, hztl⟩ | ⟨t0, hcl⟩)
          · rw [hproto_eq] at hz; simp at hz; subst hz
            exact absurd hztl hne_tl
          · rw [hproto_eq] at hcl; simp at hcl
      | cons b t' =>
        cases t' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
          refine ⟨fun hs net hnet => ?_, ?_⟩
          · obtain ⟨hv1, hv2, hhead, hisn, htl, hTie⟩ := hr.1 hs net hnet
            by_cases hres : last.start.isResumed = true
            · obtain ⟨r_flag, hr_eq⟩ : ∃ r, last.start = .resumed r := by
                cases hs0 : last.start <;> simp [Start.isResumed, hs0] at hres ⊢
              have hpair_ab : b.pair = a.pair := by
                rcases hp.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hs] at h1; cases h1
                · rw [hs] at h1; cases h1
              have hpair_bl : last.pair = b.pair := by
                rcases hp.2.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hr_eq] at h1; cases h1
                · rw [hr_eq] at h1; cases h1
              have hfol_l : Follows (some a.toConn) b.toConn last.toConn := hl.2.1
              have hcar_l : last.carried = resumeCarried a.log b.own ∧ last.agreed = a.agreed := by
                obtain ⟨_, _, hmatch⟩ := hfol_l
                rw [show last.toConn.start = .resumed r_flag from hr_eq] at hmatch
                obtain ⟨b0, hb0, hcar, hag, -⟩ := hmatch
                obtain rfl := Option.some.inj hb0
                exact ⟨hcar, hag⟩
              have hfol_b : Follows before a.toConn b.toConn := hl.1
              have ha_drop : proj (entries a.log.dropLast) = a.proto.dropLast := by
                obtain ⟨_, _, hmb⟩ := hfol_b
                rw [show b.toConn.start = .reopened from hs] at hmb
                obtain ⟨xr, _, mr, hgl_a, _⟩ := hmb
                have hne_a : a.log ≠ [] := by intro h0; rw [h0] at hgl_a; simp at hgl_a
                have hsp : a.log = a.log.dropLast ++ [.entry (.received xr mr)] := by
                  have h1 := List.dropLast_append_getLast hne_a
                  have h2 := List.getLast?_eq_some_getLast hne_a
                  rw [hgl_a] at h2
                  have hlast_eq := Option.some.inj h2
                  rw [hlast_eq]; exact h1.symm
                have hp_sp : a.proto = proj (entries a.log.dropLast) ++ [.received xr] := by
                  show proj (entries a.log) = _
                  conv_lhs => rw [hsp, entries_snoc_entry, proj_snoc_received]
                rw [hp_sp, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
              have hres_eq : proj (entries (resumedOwn [last'.toConn])) = proj (entries last.own) ++ [.received x] := by
                simp only [resumedOwn, show last'.toConn.start.isResumed = true from hres, ↓reduceIte]
                exact hown_eq
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]
              refine ⟨hv1, hv2, hhead, hisn, fun hzb => ⟨?_, ?_⟩, hTie⟩
              · have htot : a.proto.dropLast ++ (proj (entries last.own) ++ [.received x]) = last.proto ++ [.received x] := by
                  have carriedProjection : proj (entries last.carried) = a.proto.dropLast := by
                    rw [hcar_l.1, resumeCarried_proj, ha_drop]
                  rw [← List.append_assoc, ← carriedProjection]
                  show proj (entries last.carried) ++ proj (entries last.own) ++ [.received x] =
                    proj (entries (last.carried ++ last.own)) ++ [.received x]
                  rw [entries_append, proj_append]
                rw [htot, ← hcar_l.2]
                exact hvalid' net (by rw [hpair_bl, hpair_ab]; exact hnet)
              · intro last_b hglb e he
                rcases List.mem_append.mp he with he | he
                · have hres0 : proj (entries (resumedOwn [last.toConn])) = proj (entries last.own) := by
                    simp only [resumedOwn, show last.toConn.start.isResumed = true from hres, ↓reduceIte]
                  exact (htl hzb).2 last_b hglb e (by simp only [List.map_cons, List.map_nil, hres0]; exact he)
                · simp only [List.mem_singleton] at he; subst he
                  exact ht b (by simp) last_b hglb
            · have hres_eq : resumedOwn [last'.toConn] = resumedOwn [last.toConn] := by
                simp [resumedOwn, show last'.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres,
                  show last.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres]
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]; exact hr.1 hs net hnet
          · exact ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))
        | cons c t'' =>
          simp only [List.cons_append] at hr hl hp ⊢
          refine ⟨hr.1, ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))⟩
  exact hwalk none init hreop hlk hpl htime_prev

set_option maxHeartbeats 600000 in
/-- Master `TcpTopRel` + `At` + `OnTime` preservation for any non-`.process`,
non-ending arrival (`IsNonProcessReply`: `.replyAck` or `.dropSilent`) on an
open data row `at_`, updating only `s.clock` and slot `at_` to `row'`. -/
theorem arrive_nonProcess_step_rel_of_tcb {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ .TimeWait)
    (hopen : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    -- Row-field preservation on `row'`:
    (hstate : row'.state = row.state)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hsend : row'.send = row.send)
    (hrecv_f : row'.recv = row.recv)
    (hsendBuf : row'.send_buffer = row.send_buffer)
    (hrecvBuf : row'.recv_buffer = row.recv_buffer)
    (hearly : row'.early = row.early)
    (hsettings : row'.settings = row.settings)
    (hrcold : row'.recv_cold = row.recv_cold)
    (hscold : row'.send_cold = row.send_cold)
    (hsacked : row'.sacked = row.sacked)
    (hagreed : row'.agreed = row.agreed)
    (hnagle : row'.nagle = row.nagle)
    (hcc : row'.cc = row.cc)
    (hretrans : row'.retrans = row.retrans)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hut_at : row'.user_timeout_at = row.user_timeout_at)
    (hka_at : row'.keep_alive_at = row.keep_alive_at)
    (hka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hidle : row'.idle = row.idle)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (hreports : row'.reports = row.reports)
    (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit)
    (hopened : row'.opened = row.opened)
    (hcong : row'.congestion = row.congestion)
    (hkarn : row'.karn = row.karn)
    (htimers : row'.timers = row.timers)
    (hreset : row'.reset = row.reset)
    (htw_at_far : row'.tw_at_far = row.tw_at_far)
    (hreopen : row'.reopen = row.reopen)
    (hrtt : row'.rtt = row.rtt)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (htx_base : row'.tx_base_sum = row.tx_base_sum)
    (htx_max : row'.tx_max_len = row.tx_max_len)
    (hka_from : row'.keep_alive_from = row.keep_alive_from)
    (hlast_ka : row'.last_keep_alive = row.last_keep_alive)
    (hout_since : row'.outstanding_since = row.outstanding_since)
    (hlast_heard : row'.last_heard = row.last_heard)
    (hoffer_ts : row'.offer_timestamps = row.offer_timestamps)
    (hecn_en : row'.ecn.enabled = row.ecn.enabled)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hecn_cwr : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hecn_red : row'.ecn.reduced_until = row.ecn.reduced_until)
    (hecn_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hchal : row'.challenge.count.val ≤ row'.settings.challenge_limit.val)
    (hnow' : row'.now.val ≤ s'.clock.val)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound row')
    (howes_mono : row.owes = true → row'.owes = true)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred row')
    (hreply_ack : x.d.action = .replyAck → row'.ack_owed = true)
    (hts_sync' : row'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ row'.ecn.ece_owed = true)
    (hisn : row'.isn = row.isn := by first | rfl | assumption)
    (hchosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
      first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm ev
  have hne := isNonProcessReply_ne_process hact
  have hne_cl : row.state ≠ .Closed := fun h => by rw [h] at hft; exact False.elim hft
  have hnot_lis : row.state ≠ .Listen := fun h => by rw [h] at hft; exact False.elim hft
  have hclk := hrel.clock_inv
  have hq_inv := hrel.host_queue
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val := hclk.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hslot_at' : SlotSome mem s' at_ row' := by
    obtain ⟨n, hn, hlt, _⟩ := hslot; exact ⟨n, by rw [hs'_cnt]; exact hn, hlt, hs'_at⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; rw [hs'_at] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · rw [hs'_other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← hs'_cnt]; exact hn, hlt, hr⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 → (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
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
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.2.1
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.2.2.1 hwf0.2.2.2.1
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := span_of_room hwf0.2.2.2.2.2.1
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1]
      rw [UInt32.toNat_sub]
      simp only [ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := hmatch0.unsent_syn_no_syns hft heq_im
      have hnone := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil.1
      rw [hnone] at hiss_some; cases hiss_some
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hproto_inc' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hent_inc' : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  -- 1. `inc'.Ok`:
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hinc_ok0 : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    obtain ⟨net, hnet, hown_ok, htr0⟩ := hinc_ok0
    refine ⟨net, hnet, ?_, ?_⟩
    · intro e0 he0
      simp only [inc', List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown_ok e0 he0
      · trivial
    · have hvalid0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed inc.proto :=
        htr0.2.2.2.2.1
      have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
        intro y hy
        have h1' := inc_entries_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem y hy
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
      have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
        intro last0 hl0
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem last0
          (List.mem_of_getLast? hl0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
      have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
        have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hmatch0.in_names inc hinc_mem
        unfold ConnectionPortsOk; dsimp only
        have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
            | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
            | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
            | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
          intro q hq
          obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
          rcases List.mem_append.mp he with he | he
          · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
            cases en with
            | sent s n =>
              simp [Entry.event?] at hev; subst hev
              simp only [Option.some.injEq] at hfe
              have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
            | received r m0 =>
              simp [Entry.event?] at hev; subst hev
              simp only [Option.some.injEq] at hfe
              have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
            | wire w =>
              simp [Entry.event?] at hev; subst hev
              have hsh := htr0.1 (.wire w) hen
              cases w <;> simp at hsh hfe
            | user _ uc =>
              cases uc <;> simp [Entry.event?] at hev
              subst hev; simp at hfe
            | _ => simp [Entry.event?] at hev
          · simp only [List.mem_singleton] at he; subst he
            simp only [Option.some.injEq] at hfe
            rw [← hfe, hfits.1, hfits.2.1]
        intro a ha b hb; rw [hall a ha, hall b hb]
      have hss := hmatch0.state_sync hft
      have hntw_p : timeWait inc.agreed inc.proto = false := by
        rw [hss.1]; cases hs : row.state <;> first | exact absurd hs hnot_tw | rfl
      have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
        rw [hss.2.2.1, hss.2.2.2]; cases hs : row.state <;> simp
      have hvalid' := validTraceUntimed_snoc_nonProcess_open hvalid0 hmatch0.not_ended
        hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
        hports' rfl htime_p hne hnc (hrecv net hnet)
      have hloc_net : m.localAddress = net.localAddress := by
        rw [hfits.2.2]
        unfold network at hnet
        cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
          simp [hla, hra] at hnet
        · subst hnet; rfl
        · subst hnet; rfl
      rw [show entries inc'.toConn.log = entries inc.log ++ [.received x m] from hent_inc']
      exact endpointTraceUntimed_snoc_nonProcess htr0 hmatch0.no_pending_obl
        hmatch0.not_ended hntw_p hchallenge htime_tr hvalid' hloc_net hretRoute hmatch0.no_abort_call hne
        (fun _ _ hr => by rcases hact with h | h <;> rw [h] at hr <;> cases hr) hflt_at
  -- 2. `HostReads` on `toHostLog (l ++ [ev])`:
  have hreop_nm' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) :=
    incReopens_snoc_last_nonProcess
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hact
      (fun net hnet => by
        obtain ⟨net0, hnet0, _, htr'⟩ := hinc'_ok
        rw [show inc'.pair = inc.pair from rfl, hnet] at hnet0
        obtain rfl := Option.some.inj hnet0
        have h := htr'.2.2.2.2.1
        rw [show proj (entries inc'.log) = inc.proto ++ [.received x] from hproto_inc'] at h
        exact h)
      (fun prev hprev e0 he0 => by
        have hmem_p : prev ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hprev
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names prev hmem_p e0
          (List.mem_of_getLast? he0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append]
    exact hostReads_snoc_conn_received_of_tcb hR hmatch0.in_names hcs_nm hmatch0.not_ended hopen
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc'_ok hfits ⟨by rcases hact with h | h <;> simp [h], by rcases hact with h | h <;> simp [h]⟩
      hreop_nm' hdispatch
  -- 3. `ClockInv`:
  have hev_time : ev.time = some t := by
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Entry.time, hxt]; rfl
  have hlat' : r.latest (l ++ [ev]) = t := latest_snoc_at hle_l hev_time
  have hnd' : NonDecreasing (l ++ [ev]) := by
    refine nonDecreasing_snoc (t := t) hclk.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte) ?_
    intro te hte
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hte
    exact hte.symm.trans hxt
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) :=
    { key_eq := by rw [hs'_key]; exact hclk.key_eq
      non_decreasing := hnd'
      clock_eq := by rw [hs'_clk, hlat', ht_val]
      host_time_le := fun e0 he0 ta hta => by
        rw [toHostLog_append, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
        · simp only [ev, toHostLog, List.mem_singleton] at he0; subst he0
          simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta, hxt]
          change t ≤ s'.clock.val
          rw [ht_val, hs'_clk]
      owed_cap_pos := by rw [hs'_owed]; exact hclk.owed_cap_pos
      owed_cap_ok := by rw [hs'_owed]; exact hclk.owed_cap_ok
      owed_len_le := by rw [hs'_owed, hs'_len]; exact hclk.owed_len_le
      owed_start_lt := by rw [hs'_owed, hs'_start]; exact hclk.owed_start_lt
      turn_bound := fun n hn hpos => by rw [hs'_turn]; exact hclk.turn_bound n (by rw [← hs'_cnt]; exact hn) hpos
      deferred_clock := fun hdm => by
        rw [hs'_da, hs'_clk]; exact Nat.le_trans (hclk.deferred_clock (by rw [← hs'_dm]; exact hdm)) (by omega)
      row_now_le := fun i r0 hs' => by
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst hi_eq; subst hr_eq; exact hnow'
        · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
      row_ecn_hold_clock := fun i r0 hs' => by
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst hi_eq; subst hr_eq
          exact (hclk.row_ecn_hold_clock i row hslot).of_frame hstate
            (fun h => hecn_hold.symm.trans h) (congrArg conn.Timers.retransmit htimers)
            (by rw [hs'_clk]; omega)
        · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega)
      row_fresh_isn := fun i r0 hs' => by
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst hi_eq; subst hr_eq
          exact (hclk.row_fresh_isn i row hslot).of_frame (fun f => by rw [← hreopen]; exact f)
            hisn hstate hsend hends hchosen (by rw [hs'_clk]; omega)
        · exact (hclk.row_fresh_isn i r0 hs).clock_mono (by rw [hs'_clk]; omega) }
  -- 4. `HostQueueInv`:
  have howed_l' : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    obtain ⟨ost, host, -⟩ := hq_inv.owed_match
    rw [show owedFrom OwedState.empty l = some ost from host]
    simp [owedFrom, HostCalls.owedStep, ev, noDeferredReply]
  have hprs_l' : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hq_inv.pending_reports_match
    rw [show pendingReportsFrom [] l = some prs from hprs]
    simp [pendingReportsFrom, reportsStep, ev]
  have hq' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq_inv.owed_match
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [hs'_len]; exact hlen_ost,
        fun k hk => by rw [hs'_owed, hs'_start]; exact hrep_ost k (by rw [← hs'_len]; exact hk),
        hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi, hrid, hrst, hom⟩ := hab_fwd nm0 entry hmem
      rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0
        exact ⟨at_, row', ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hslot_at', by rw [hrec_id']; exact hrid, by rw [hreset]; exact hrst, hom⟩
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi', hrid, hrst, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi hrst
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']; exact hab_bwd at_ row ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hslot (by rw [← hreset]; exact hrst)
      · exact hab_bwd i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi0 hrst
    · rintro ⟨i, r0, hsi, hne0, hdef0⟩
      rw [hs'_dm]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hq_inv.deferred_rows_sync ⟨at_, row, hslot, by rw [← hstate]; exact hne0, by rw [← hdef']; exact hdef0⟩
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef0⟩
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']
        exact List.mem_append_left _ (hq_inv.deferred_row_logged at_ row hslot
          (by rw [← hstate]; exact hne0) (by rw [← hdef']; exact hdef0))
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef0)
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact TcpLayerTopInv.DeferredTwLive.frame (hq_inv.deferred_tw_live at_ row hslot
          (by rw [← hstate]; exact hne0) (by rw [← hdef']; exact hdef0)) hstate
          (by rw [htimers]) htw_at_far
      · exact hq_inv.deferred_tw_live i r0 hsi0 hne0 hdef0
    · intro hdo; rw [hs'_len]; exact hq_inv.deferred_owed_imp (by rw [← hs'_dm]; exact hdo)
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro i r0 hsi
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hreports]; exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) at_ row hslot
      · exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) i r0 hsi0
    · intro hadv i r0 hsi
      have hadv0 : s.advice_owed = false := by rw [← hs'_adv]; exact hadv
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hretrans]; exact hq_inv.advice_owed_sound hadv0 at_ row hslot
      · exact hq_inv.advice_owed_sound hadv0 i r0 hsi0
    · refine ⟨prs, by rw [hprs_l']; exact hprs, hnodup_prs, fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
      · rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0
          unfold rowPendingReports; rw [hreports]; exact hpend_iff at_ row hslot
        · exact hpend_iff i r0 hsi0
      · rw [hprs_iff nm0 rp]
        constructor
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
          · subst i; subst r0
            exact ⟨at_, row', hslot_at', by rw [hrec_id']; exact hrid, by unfold rowPendingReports; rw [hreports]; exact hrp⟩
          · exact ⟨i, r0, hsi', hrid, hrp⟩
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            exact ⟨at_, row, hslot, by rw [hrec_id'] at hrid; exact hrid, by unfold rowPendingReports at hrp; rw [hreports] at hrp; exact hrp⟩
          · exact ⟨i, r0, hsi0, hrid, hrp⟩
  -- 5. `RowMatchesInc` for `row'` and unchanged other rows:
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 := by
    have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    exact ⟨hwf0.2.1, Nat.le_trans hwf0.2.2.1 hwf0.2.2.2.1, span_of_room hwf0.2.2.2.2.2.1⟩
  have hrwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824 :=
    ((hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro hne_ss rs hrs
    obtain ⟨net0, hnet0, _, _⟩ := (hR.1 nm hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; unfold rowPhase
      cases hst : row.state <;> simp [hst, HasFourTuple] at hft hne_ss ⊢
    have hro := ((hrecv net0 hnet0).2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hreply_ne_ss : x.d.action = .replyAck → row.state ≠ .SynSent := by
    intro hrep hss
    obtain ⟨net0, hnet0, -, -⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
    have haok := (hrecv net0 hnet0).2.2.2.2.2.2.2.1
    have hph_ss : phase inc.agreed inc.proto =
        if row.send.iss.val < row.send.max.val then .synSent else .start := by
      have hp := hmatch0.phase_eq
      unfold rowPhase at hp
      rwa [hss] at hp
    unfold ActionOk at haok
    rw [hph_ss, hrep] at haok
    by_cases sent : row.send.iss.val < row.send.max.val
    · simp only [ite_eq_left sent] at haok
      split_ifs at haok; simp at haok
    · simp only [ite_eq_right sent] at haok
      split_ifs at haok; simp at haok
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    rowMatchesInc_snoc_nonProcess_open (bufLaw laws) (runsLaw laws) hft hmatch0 hact hnc hq hflt_at
      hflt_row hrwin hrn hack_mono (fun hrep => ⟨hreply_ack hrep, hreply_ne_ss hrep⟩)
      hstate hends hbound hsend hrecv_f hsendBuf hrecvBuf hearly hsettings hrcold hscold hagreed hnagle hretrans hut_ms hka_ms htos hhop
      hopened hreopen hcong hcc hkarn htimers hrtt hidle hprobes hprobe_ans hlast_heard hka_from hka_owed hlast_ka hout_since
      hoffer_ts hecn_en hhas_rxw hlast_rxw hnow_ge hecn_cwr hecn_red hecn_hold hts_sync' hece_sync'
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, names_append, List.mem_append]
    simp only [ev, toHostLog, names, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ hmatch0.in_names), Or.inl⟩
  have hmatch_other : ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i r0) r0 inc0 := by
    intro i r0 inc0 hne_i hm0
    have hsub_eq : subLog (slotRecordId i r0) (toHostLog (l ++ [ev])) =
        subLog (slotRecordId i r0) (toHostLog l) := by
      rw [toHostLog_append, subLog_append]
      have hne_id : nm ≠ slotRecordId i r0 := (hother_id_ne i r0 hne_i).symm
      simp [ev, toHostLog, subLog, hne_id]
    exact { hm0 with
      in_names := (hnames_eq _).mpr hm0.in_names
      listen_sync := fun hlis => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
        refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
        simp only [toHostLog_append, ev, toHostLog]
        rw [awaitsAt_snoc_nonOpen (slotRecordId i r0) nm (toHostLog l) _ rfl]; exact h4
      syn_recv_listen_carried := fun h1 h2 h3 => by
        obtain ⟨hstart, hlistens, hlisten, hproj, hbound, hentries, htrace⟩ :=
          hm0.syn_recv_listen_carried h1 h2 h3
        refine ⟨hstart, hlistens, hlisten, hproj, ?_, hentries, htrace⟩
        simp only [toHostLog_append, ev, toHostLog]
        rw [awaitsAt_snoc_nonOpen (slotRecordId i r0) nm (toHostLog l) _ rfl]
        exact hbound }
  -- 6. `RowsInv`:
  have hreop_clean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev])), ∀ inc0 ∈ cs' nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (hnames_eq nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.reopen_no_syn_data _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m0 hcar
      · exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0 hcar
    · simp only [cs', heq, ↓reduceIte] at hinc0
      exact hRows.reopen_no_syn_data _ hnm_l inc0 hinc0 y m0 hcar
  -- `inc'` ends in a `.replyAck` / `.dropSilent` arrival, so it does not return to LISTEN.
  have hns_inc' : nextStart inc'.toConn = .fresh := by
    unfold nextStart
    rw [show inc'.toConn.proto = inc.proto ++ [.received x] from hproto_inc',
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    rcases hact with h | h <;> simp [h]
  have hls' : ∀ nm0 ∈ names (toHostLog (l ++ [ev])), ∀ inc0 ∈ cs' nm0,
      nextStart inc0.toConn = .listen →
        proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 hnm0 inc0 hinc0 hns
    have hnm_l := (hnames_eq nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.listen_start_clean _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hns
      · rw [hns_inc'] at hns; cases hns
    · simp only [cs', heq, ↓reduceIte] at hinc0
      exact hRows.listen_start_clean _ hnm_l inc0 hinc0 hns
  have hRows' : RowsInv mem laws config key s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreop_clean', hls', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hs'_cnt]; exact hc, hle⟩
    · intro i r0 g hs' hnm
      have hnm_l := (hnames_eq _).mp hnm
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hgen]; exact hRows.gen_mono at_ row g hslot hnm_l
      · exact hRows.gen_mono i r0 g hs hnm_l
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hcold'
      · exact hRows.cold_mask_sound i r0 hs
    · intro i r0 hs' hne0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hreset]; exact hRows.live_no_reset at_ row hslot (hstate ▸ hne0)
      · exact hRows.live_no_reset i r0 hs hne0
    · intro i r0 hs' hne0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hreports]; exact hRows.live_no_close_report at_ row hslot (hstate ▸ hne0)
      · exact hRows.live_no_close_report i r0 hs hne0
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hsend]; exact hRows.est_fin_none at_ row hslot
      · exact hRows.est_fin_none i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hrecv_f]; exact hRows.est_recv_fin at_ row hslot
      · exact hRows.est_recv_fin i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hrecvBuf]; exact hRows.rx_shift_eq at_ row hslot
      · exact hRows.rx_shift_eq i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hretrans]; exact hRows.retrans_limits_wf at_ row hslot
      · exact hRows.retrans_limits_wf i r0 hs
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hsend]; exact hRows.syn_una_iss_sync at_ row hslot hft
      · exact hRows.syn_una_iss_sync i r0 hs hft0
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hends, hscold]; exact hRows.ts_offset_sync at_ row hslot hft
      · exact hRows.ts_offset_sync i r0 hs hft0
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hagreed]; exact hRows.receive_shift_sync at_ row hslot hft
      · exact hRows.receive_shift_sync i r0 hs hft0
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hsend, hrecv_f, hrecvBuf, hearly, hagreed]; exact hRows.pre_sync_clean at_ row hslot
      · exact hRows.pre_sync_clean i r0 hs
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; unfold textStart; rw [hsend, hsendBuf]; exact hRows.send_max_le_buf at_ row hslot hft
      · exact hRows.send_max_le_buf i r0 hs hft0
    · intro nm0 hnm0 inc0 hinc0 hcr
      have hnm_l := (hnames_eq nm0).mp hnm0
      by_cases heq : nm0 = nm
      · subst heq
        simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
        rcases hinc0 with hp | rfl
        · exact hRows.all_syns_ws _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · rw [hproto_inc'] at hcr ⊢
          have hcr0 : crossingSyns inc.proto = false := by
            rw [crossingSyns_snoc_nonProcess _ _ hne] at hcr; exact hcr
          rw [ourSyns_snoc_received, peerSyns_snoc_nonProcess _ _ hne hnc]
          exact hRows.all_syns_ws _ hnm_l inc hinc_mem hcr0
      · simp only [cs', heq, ↓reduceIte] at hinc0
        exact hRows.all_syns_ws _ hnm_l inc0 hinc0 hcr
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0
        have hwf0 := hRows.slot_wf at_ row hslot
        have hgl_at : (cs' (slotRecordId at_ row')).getLast? = some inc' := by
          rw [hrec_id']; simp [cs', inc']
        refine ⟨by rw [hrecvBuf]; exact hwf0.1, by rw [hsendBuf]; exact hwf0.2.1,
          by rw [hrecvBuf]; exact hwf0.2.2.1, by rw [hsendBuf]; exact hwf0.2.2.2.1,
          by rw [hearly]; exact hwf0.2.2.2.2.1, by rw [hsacked]; exact hwf0.2.2.2.2.2.1,
          by
            change TcpLayerSackInv.RunsInv (runsLaw laws) row'.sacked (row'.send.una.val + 1) row'.send.max.val
            rw [hsacked, hsend]
            exact hwf0.2.2.2.2.2.2.1,
          by rw [hrecv_f, hearly, hrecvBuf]; exact hwf0.2.2.2.2.2.2.2.1,
          by rw [hack_delay]; exact hwf0.2.2.2.2.2.2.2.2.1,
          hchal,
          by rw [hka_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hut_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hidle, hka_ms, hut_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun hcl => absurd (hstate ▸ hcl) hne_cl,
          fun hlis => absurd (hstate ▸ hlis) hnot_lis,
          fun _ => ?_⟩
        have hfw := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        obtain ⟨_, _, _, hgen_pos⟩ := hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨by rw [hsend]; exact hfw.1, by rw [hsend]; exact hfw.2.1,
          by rw [hsend]; exact hfw.2.2.1, by rw [hsend]; exact hfw.2.2.2.1,
          by rw [hsend]; exact hfw.2.2.2.2.1, by rw [hsend, sendEnd_congr hsend hsendBuf, isnRoom_congr hisn]; exact hfw.2.2.2.2.2.1,
          by rw [hsend]; exact hfw.2.2.2.2.2.2.1, by rw [hsend]; exact hfw.2.2.2.2.2.2.2.1,
          by rw [hagreed]; exact hfw.2.2.2.2.2.2.2.2.1, by rw [hagreed]; exact hfw.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.1, by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f, hagreed]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt_cfg]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hka_from]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by rw [hretrans]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by rw [hout_since]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by rw [hlast_heard]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by unfold TxChecksumAndMtuOk; rw [hends, htx_base, htx_max]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hcong, hcc]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by unfold textStart; rw [hsend, hsendBuf]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f, hrecvBuf]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hretrans]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.imp id (fun h => Nat.le_trans h hnow_ge),
          inc', hgl_at, by rw [hrec_id']; exact hmatch', by rw [hgen]; exact hgen_pos⟩
      · have hwf := hRows.slot_wf i r0 hs
        have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne_i]
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro hst
          obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩
        · intro hft0
          have hft_wf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
          obtain ⟨inc0, hgl, hm0, hg⟩ := hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact ⟨hft_wf.1, hft_wf.2.1, hft_wf.2.2.1, hft_wf.2.2.2.1, hft_wf.2.2.2.2.1,
            hft_wf.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', by rw [hstate]; exact hne_cl, hrec_id', hmatch'⟩ hno
        · simpa [cs', heq] using hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        by_cases hi : i = at_
        · subst i
          obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
          rw [hr0] at hr1; have hr_eq := Option.some.inj (ok_inj hr1); subst r0
          have hnm_eq : nm0 = nm := hnm_i.symm
          subst nm0
          simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte,
            List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
            have hend_t := TcpLayerTopDataRelOnTime.linked_init_ended hlk inc0 hp
            rw [hm0.not_ended] at hend_t; cases hend_t
          · exact hno ⟨at_, row', hslot_at', by rw [hstate]; exact hne_cl, hrec_id', hmatch'⟩
        · exact hno ⟨i, r0, (hslot_fwd i r0 hs).resolve_left (fun h0 => hi h0.1) |>.2,
            hne0, hnm_i, by rw [← hnm_i]; exact hmatch_other i r0 inc0 hi (hnm_i ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hinc_l hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclk' hR' hreop_clean' hls' hnm0 hinc0 hend⟩
    · intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1
        rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; exact absurd rfl hne_ij
        · rw [hends]; exact hRows.unique_tcb at_ j row r2 hne_ij hslot h2 (hstate ▸ hf1) hf2
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hends]; exact hRows.unique_tcb i at_ r1 row hne_ij h1 hslot hf1 (hstate ▸ hf2)
        · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
    · intro i j r1 r2 hne_ij hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1
        rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; exact absurd rfl hne_ij
        · rw [hends, hbound]; exact hRows.unique_listen at_ j row r2 hne_ij hslot h2 (hstate ▸ hl1) hl2
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hends, hbound]; exact hRows.unique_listen i at_ r1 row hne_ij h1 hslot hl1 (hstate ▸ hl2)
        · exact hRows.unique_listen i j r1 r2 hne_ij h1 h2 hl1 hl2
    · intro i r0 inc0 hact_i hftw
      rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0
        have hinc_eq : inc0 = inc' := by
          have hgl := hact_i.2.2.1
          rw [hrec_id'] at hgl; simp [cs', inc'] at hgl; exact hgl.symm
        subst hinc_eq
        have hact0 : ActiveRowInc mem laws s cs l at_ row inc :=
          ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩
        obtain ⟨h1, h2, saved, pre, prev, savedRead, records, body, bodySeat⟩ :=
          hRows.reopen_saved_sync at_ row inc hact0 (by rw [← hreopen]; exact hftw)
        refine ⟨by rw [hstate]; exact h1, h2, saved, pre, prev, by rw [hreopen]; exact savedRead, ?_, ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs bodySeat hsend hreopen hisn⟩
        · rw [hrec_id']; simp only [cs', ↓reduceIte]
          have hinit_eq : init = pre ++ [prev] := by
            have h1' : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
              simpa [List.append_assoc] using hcs_nm.symm.trans records
            exact List.append_inj_left' h1' rfl
          rw [hinit_eq]; simp [List.append_assoc, inc']
        · have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono body hnow_ge
          have settingsRead := settings_observers_snoc_rx tcpEndpointConfig (entries inc.log) x m hact
          unfold TcpLayerTopTimersTickSlot.ReopenBody at retimed ⊢
          dsimp only
          rw [hsettings, hreopen, hends, hrecvBuf, hent_inc',
            settingsRead.1, settingsRead.2.1, settingsRead.2.2.1, settingsRead.2.2.2.1,
            settingsRead.2.2.2.2.1, settingsRead.2.2.2.2.2.1, settingsRead.2.2.2.2.2.2.1,
            settingsRead.2.2.2.2.2.2.2.1]
          exact retimed
      · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne_i]
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
          rw [← hcs_eq]; exact hact_i.2.2.1
        have hwf_i := hRows.slot_wf i r0 hs
        have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
          cases hst : r0.state with
          | Closed => exact absurd hst hact_i.2.1
          | Listen =>
            obtain ⟨_, inc1, hgl1, hm1, _⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
            rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
            obtain ⟨inc1, hgl1, hm1, _⟩ := (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
        have hact0 : ActiveRowInc mem laws s cs l i r0 inc0 := ⟨hs, hact_i.2.1, hgl, hm0⟩
        obtain ⟨h1, h2, saved, pre, prev, savedRead, records, body, bodySeat⟩ :=
          hRows.reopen_saved_sync i r0 inc0 hact0 hftw
        exact ⟨h1, h2, saved, pre, prev, savedRead, by rw [hcs_eq]; exact records, body, bodySeat⟩
  -- Helper: active row in `(s', cs', l ++ [ev])` came from `(s, cs, l)`:
  have hact_to_old : ∀ i r0 inc0, ActiveRowInc mem laws s' cs' (l ++ [ev]) i r0 inc0 →
      (i = at_ ∧ r0 = row' ∧ inc0 = inc') ∨ (i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc0) := by
    intro i r0 inc0 hact_i
    rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
    · subst i; subst r0; left
      have hgl := hact_i.2.2.1; rw [hrec_id'] at hgl; simp [cs', inc'] at hgl
      exact ⟨rfl, rfl, hgl.symm⟩
    · right
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
        simp [cs', hother_id_ne i r0 hne_i]
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by rw [← hcs_eq]; exact hact_i.2.2.1
      have hwf_i := hRows.slot_wf i r0 hs
      have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
        cases hst : r0.state with
        | Closed => exact absurd hst hact_i.2.1
        | Listen =>
          obtain ⟨_, inc1, hgl1, hm1, _⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
          obtain ⟨inc1, hgl1, hm1, _⟩ := (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
      exact ⟨hne_i, hs, hact_i.2.1, hgl, hm0⟩
  have hact0_at : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩
  -- 7. `NotBeforeInv`:
  have hNB' : NotBeforeInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i hrt_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rw [htimers] at hrt_ne ⊢; rw [hrtt]
        obtain ⟨ta, hta1, hta2⟩ := hNB.rto_floor at_ row inc hact0_at hrt_ne
        exact ⟨ta, Nat.le_trans hta1 hnow_ge, hta2⟩
      · exact hNB.rto_floor i r0 inc0 hact0 hrt_ne
    · intro i r0 inc0 hact_i hper_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rw [htimers] at hper_ne ⊢
        obtain ⟨ta, hta1, hta2⟩ := hNB.persist_floor at_ row inc hact0_at hper_ne
        exact ⟨ta, Nat.le_trans hta1 hnow_ge, hta2⟩
      · exact hNB.persist_floor i r0 inc0 hact0 hper_ne
    · intro i r0 inc0 hact_i
      have clock : s.clock.val ≤ s'.clock.val := by rw [hs'_clk]; exact Nat.le_max_right _ _
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        unfold PersistWake
        rw [htimers, hsend, hagreed]
        exact (hNB.persist_at_una at_ row inc hact0_at).clock_mono clock
      · exact (hNB.persist_at_una i r0 inc0 hact0).clock_mono clock
    · intro i r0 inc0 hact_i htw
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact absurd (hstate ▸ htw) hnot_tw
      · exact hNB.time_wait_exact i r0 inc0 hact0 htw
    · intro i r0 hs' hne_tw
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [htimers, htw_at_far]; exact hNB.time_wait_only at_ row hslot hnot_tw
      · exact hNB.time_wait_only i r0 hs hne_tw
    · intro i r0 hs' hut_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        rw [hut_ms, hstate, hsend, hka_ms, hprobes]
        exact hNB.user_timeout_valid at_ row hslot (by rw [← hut_at]; exact hut_ne)
      · exact hNB.user_timeout_valid i r0 hs hut_ne
    · intro i r0 hs' hid_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        rw [htimers] at hid_ne ⊢
        obtain ⟨hel, ta, hta1, hta2⟩ := hNB.idle_positive_and_eligible at_ row hslot hid_ne
        refine ⟨?_, ta, Nat.le_trans hta1 hnow_ge, hta2⟩
        unfold IdleEligibleOrUserTimeoutActive at hel ⊢
        rw [hidle, hka_at, hka_ms, hka_owed, hstate, hsend, hut_at, hut_ms, hprobe_ans, hprobes]
        exact hel
      · exact hNB.idle_positive_and_eligible i r0 hs hid_ne
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        obtain ⟨h1, h1b, h2, h3, h4⟩ := hNB.idle_deadlines_exact at_ row hslot
        refine ⟨by rw [htimers, hka_at, hut_at]; exact h1,
          fun hka => by rw [hka_owed]; exact h1b (hka_ms ▸ hka),
          fun hoff => by rw [hka_at, hut_at, hka_owed]; exact h2 (hidle ▸ hoff),
          fun hon => ?_,
          KaOwedDue.frame h4 hka_owed (by rw [hsend]) (by rw [hsend]) hka_from hka_ms hlast_ka
            (by rw [hrtt]) hnow_ge⟩
        obtain ⟨hka_eq, hut_eq⟩ := h3 (hidle ▸ hon)
        refine ⟨?_, ?_⟩
        · unfold keepAliveDeadline at hka_eq ⊢
          rw [hka_at, hstate, hka_owed, hka_ms, hsend, hka_from, hprobes, hrtt, hlast_ka]; exact hka_eq
        · unfold userTimeoutDeadline at hut_eq ⊢
          rw [hut_at, hstate, hprobe_ans, hut_ms, hsend, hout_since, hka_ms, hprobes, hlast_heard, hka_from, hrtt]; exact hut_eq
      · exact hNB.idle_deadlines_exact i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hrtt_cfg]; exact hNB.rtt_min_floor at_ row hslot
      · exact hNB.rtt_min_floor i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [htimers]; exact hNB.timers_wake_eq at_ row hslot
      · exact hNB.timers_wake_eq i r0 hs
  -- 8. `DueInv`:
  have hrow_rd_mono : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    intro h0; rcases h0 with ho | hd
    · exact Or.inl (howes_mono ho)
    · exact Or.inr (by rw [hdef']; exact hd)
  have hDue' : DueInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i how_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rcases hact with hr | hd
        · exact hreply_owes hr
        · rw [hproto_inc', owedReplies_snoc_dropSilent _ _ _ hd] at how_ne
          exact hrow_rd_mono (hDue.owed_conn_replies at_ row inc hact0_at how_ne)
      · exact hDue.owed_conn_replies i r0 inc0 hact0 how_ne
    · intro i r0 inc0 hact_i hss_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        intro hmax_eq
        rcases hDue.active_open_syn_due at_ row inc hact0_at (hstate ▸ hss_i) (hsend ▸ hmax_eq) with
          hrd | ⟨hlt, hrt | hsat⟩
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr ⟨by rw [hsend]; exact hlt, Or.inl (by rw [htimers]; exact hrt)⟩
        · exact Or.inr ⟨by rw [hsend]; exact hlt, Or.inr (by rw [hrtt, hs'_clk]; omega)⟩
      · exact fun hnx => (hDue.active_open_syn_due i r0 inc0 hact0 hss_i hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hs'_clk]; omega)⟩)
    · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rw [hproto_inc'] at hidx
        have hle_idx : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_idx with hlt | heq
        · rw [getElem?_snoc_lt hlt] at hidx
          rw [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at hneeds
          have hno_ack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
              acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
            intro k tx hik hk
            have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            have := hno_ack k tx hik (by rw [hproto_inc', getElem?_snoc_lt hklt]; exact hk)
            rwa [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at this
          obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0_at hidx hneeds hno_ack0
          refine ⟨by rw [hstate]; exact h1, by rw [hstate]; exact h2, by rw [hstate]; exact h3, ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | ⟨ht_ne, ht_lt⟩
          · exact Or.inl ⟨hack_mono ha, howes_mono ho⟩
          · refine Or.inr (Or.inl ⟨hack_mono ha, by rw [hdef']; exact hdef, ?_⟩)
            rcases hsub with hdb | hle_c
            · exact Or.inl (by rw [hrec_id']; exact ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
            · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
          · exact Or.inr (Or.inr ⟨by rw [htimers]; exact ht_ne, by rw [htimers]; exact ht_lt⟩)
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds
          rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx hact0 hidx hneeds hno_ack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
        · exact Or.inl h1'
        · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
          rcases hsub with hdb | hle_c
          · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
          · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
        · exact Or.inr (Or.inr h3')
    · intro i r0 inc0 t0 hact_i heo
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        have heo0 : earliestOutstanding inc.agreed inc.proto = some t0 := by
          unfold earliestOutstanding at heo ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at heo; exact heo
        obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 hact0_at heo0
        refine ⟨by rw [hsend]; exact hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl (by rw [htimers]; exact hrt))
        · exact Or.inr (Or.inr (hsat.of_frame
            (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
            (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
      · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i r0 inc0 t0 hact0 heo
        refine ⟨hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hlt
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        have hlt0 : row.send.una.val < row.send.max.val := by rw [← hsend]; exact hlt
        rcases hDue.unacked_retransmit_armed at_ row inc hact0_at hlt0 with hrt | hsat | hl
        · exact Or.inl (by rw [htimers]; exact hrt)
        · exact Or.inr (Or.inl (hsat.of_frame
            (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
            (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
        · exact Or.inr (Or.inr (by rw [hstate]; exact hl))
      · exact (hDue.unacked_retransmit_armed i r0 inc0 hact0 hlt).imp_right
          (fun h => h.imp_left (fun hsat => hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 b0 hact_i hpw hbuf
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        have hpw0 : peerAckWindow inc.agreed inc.proto = some (b0, 0) := by
          unfold peerAckWindow at hpw ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at hpw; exact hpw
        obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 hact0_at hpw0 (by rw [← hsendBuf]; exact hbuf)
        rw [hsend, htimers]
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inl hrt_zwp))
          · exact Or.inr (Or.inr (Or.inr (hsat.of_frame
              (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
              (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega))))
        · rcases hz2 hlt with hrd | hrt | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hrt)
          · exact Or.inr (Or.inr (hsat.of_frame
              (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
              (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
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
      · subst i; subst r0; subst inc0
        rcases hDue.fin_queued_progress at_ row inc hact0_at (by rw [← hsend]; exact hfin) with hrd | hbuf | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl (by rw [hsend]; exact hbuf))
        · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp (by rw [htimers]) hecn_hold)))
        · exact Or.inr (Or.inr (Or.inr (by rw [hrtt, hs'_clk]; omega)))
      · rcases hDue.fin_queued_progress i r0 inc0 hact0 hfin with a | b | c | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin huna hlen hfree
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        exact hrow_rd_mono (hDue.fin_queued_ready at_ row inc hact0_at
          (hsend ▸ hfin) (hsend ▸ huna) (hsendBuf ▸ hlen) (hecn_hold ▸ hfree))
      · exact hDue.fin_queued_ready i r0 inc0 hact0 hfin huna hlen hfree
    · intro i r0 inc0 hact_i hft_i hne_ss hpos heq
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rcases hDue.unsent_progress at_ row inc hact0_at hft (hstate ▸ hne_ss) (hsendBuf ▸ hpos) (hsend ▸ heq) with hrd | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp (by rw [htimers]) hecn_hold))
        · exact Or.inr (Or.inr (by rw [hrtt, hs'_clk]; omega))
      · rcases hDue.unsent_progress i r0 inc0 hact0 hft_i hne_ss hpos heq with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
    · intro i r0 hs' hrst_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        exact howes_mono (hDue.pending_reset_tracked at_ row hslot (by rw [← hreset]; exact hrst_ne))
      · exact hDue.pending_reset_tracked i r0 hs hrst_ne
    · intro i r0 inc0 hact_i hnot_np
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact absurd hmatch'.no_pending_obl hnot_np
      · obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0 hact0 hnot_np
        exact ⟨h1, by rw [hs'_rep]; exact h2⟩
  -- 9. `Allowed` & `Kept`:
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [ev]) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro e member
    rw [List.mem_singleton] at member
    subst e
    intro ti prot equal
    change CallsEv.host _ = CallsEv.unmatchedIcmp ti prot at equal
    cases equal
  have hall_exact : r.Allowed (l ++ [ev]) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs', hR'⟩, ⟨ost, host⟩, ⟨prs, hprs⟩, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ [.below b]) :=
    kept_snoc_arrive_burst hrel.kept b nm inc.pair x m hb rfl rfl rfl rfl hall_exact
  -- 10. `At` & `OnTime`:
  have hat' : r.At t [ev] := by
    intro e0 he0 te hte
    simp only [List.mem_singleton] at he0; subst he0
    simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, Ev.time, Entry.time, ev,
      Option.some.injEq] at hte
    exact hte.symm.trans hxt
  have hot' : OnTime r l [ev] t t := by
    intro hrec
    have hsub : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR' hRows'
      hsub hle_l (by rw [hlat']) ?_ ?_ unmatched
    · intro i r0 inc0 hact_i
      by_cases hnm_eq : slotRecordId i r0 = nm
      · right
        have hinc_eq : inc0 = inc' := by
          have hgl := hact_i.2.2.1
          simp only [cs', hnm_eq, ↓reduceIte,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            Option.some.injEq] at hgl
          exact hgl.symm
        subst hinc_eq
        have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
          intro ev0 hev0
          have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem ev0 hev0
          rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
        obtain ⟨hd0, hfr0⟩ := ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
          hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
          (hRows.listen_start_clean nm hmatch0.in_names) hproto_le_l
        rw [hnm_eq, hproto_inc']
        refine ⟨?_, ?_⟩
        · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
            · exact hlt
            · subst heq; simp at hidx; subst hidx
              unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
          rw [getElem?_snoc_lt hlt_idx] at hidx
          rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
          have hle_j : j ≤ inc.proto.length := by
            have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
          rcases Nat.lt_or_eq_of_le hle_j with hltj | heqj
          · rw [getElem?_snoc_lt hltj] at hej
            rcases hd0 idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk, htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · exact Or.inr (ackDeferredBelow_mono hsub hdb)
          · subst heqj; simp at hej; subst hej
            have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle_ej
            rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · exact Or.inr (ackDeferredBelow_mono hsub hdb)
        · intro idx rx hidx hneeds hle_t
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
            · exact hlt
            · subst heq; simp at hidx; subst hidx
              unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
          rw [getElem?_snoc_lt hlt_idx] at hidx
          rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
          rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
          · left
            exact ⟨k, tx, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
              by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
          · exact Or.inr (ackDeferredBelow_mono hsub hdb)
      · left
        exact ⟨by simp [cs', hnm_eq], (hnames_eq _).mp hact_i.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', by rw [hstate]; exact hne_cl, hrec_id', hmatch'⟩ hno
        · simpa [cs', heq] using hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, _, _, _, hm0⟩
        have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
        rw [hm0.not_ended] at hend_t; cases hend_t
      exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩
  have noWireClose : NoWireClose (toHostLog [ev]) :=
    NoWireClose.conn (by intro _ equal; cases equal)
  have noWireClose_nrc : NoRttClearLog (toHostLog [ev]) :=
    NoRttClearLog.conn (by intro _ equal; cases equal)
  have noActiveOpen : NoActiveOpen (toHostLog [ev]) :=
    NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)
  exact ⟨⟨hkept', hclk', hq', ⟨cs', hR', hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose, hrel.no_rtt_cleared.appendCalls noWireClose_nrc,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot'⟩

abbrev arrive_nonProcess_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ .TimeWait)
    (hph_ne : phase inc.agreed inc.proto ≠ .start) :=
  @arrive_nonProcess_step_rel_of_tcb M Bf Rn Rw Ow mem laws config key s s' cs l h now b
    at_ row row' init inc x m hrel hR hRows hNB hDue hslot hft hnot_tw (.inl hph_ne)

#print axioms arrive_nonProcess_step_rel

end TcpLayerTopDataArriveRfcCore
