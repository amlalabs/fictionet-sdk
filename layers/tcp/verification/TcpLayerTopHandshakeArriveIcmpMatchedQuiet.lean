import TcpLayerTopStreamClosed
import TcpLayerTopHandshakeIcmpSpecsReading
import TcpLayerTopHandshakeIcmpSpecsFlightAbort
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopHandshakeArriveIcmpHelpers
import TcpLayerTopHandshakeArriveIcmpQuietTrace
import TcpLayerTopHandshakeArriveIcmpHostReads
import TcpLayerTopHandshakeArriveIcmpNote

/-! # TcpLayerTopHandshakeArriveIcmp: case 1/3: a matched ICMP error the row keeps without a report -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp
open TcpLayerScoreboard (ok_inj)

/-! ## Case 1/3: Matched ICMP the row keeps without a report (`[.host (.conn nm .icmp)]`)

The selected record logs the error it was sent (RFC 9293 §3.9.2.2 MUST-54,
"directing it to the connection that created the error"), also when it then
ignores it: a Source Quench (MUST-55), or a quoted sequence outside
SND.UNA..SND.NXT (RFC 5927 §4.1); or keeps an in-flight hard or soft error with
reports off (RFC 1122 §4.2.3.9, SHLD-20). -/

theorem arrive_icmp_matched_quiet {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 ch : Bool) (se : Option fictionet_interface_datagrams.IcmpMessage)
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (heff : eff.val = max s.clock.val now.val)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    {said : icmp.Reading}
    (reading : icmp.reading msg v6 = ok said)
    (hroute :
      (said = .Quench ∧ ch = row.changed ∧ se = row.soft_error) ∨
      (∃ (quoted_seq : U32) (pos : U64),
        (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val) ∧
        seq.lift_seq row.send.una quoted_seq = ok pos ∧
        (pos < row.send.una ∨ row.send.max ≤ pos) ∧
        ch = row.changed ∧ se = row.soft_error) ∨
      ((said = .Hard ∨ said = .Soft) ∧ row.settings.reports = .Off ∧ ch = true ∧ se = some msg) ∨
      ((tcpErroredOf e).soft = false ∧
        (∀ a pre limit, (tcpErroredOf e).pathMtuFeedback a pre limit = none) ∧
        ch = row.changed ∧ se = row.soft_error))
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = at_ then ok (some { row with changed := ch, incarnation.soft_error := se })
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) := by
  let row' : conn.Conn Bf Rn := { row with changed := ch, incarnation.soft_error := se }
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hrep_owed_imp : s'.reports_owed = false → s.reports_owed = false := fun hf => by
    rcases hf_ro with ht | heq
    · rw [ht] at hf; cases hf
    · rwa [← heq]
  have hrep_owed_true : s.reports_owed = true → s'.reports_owed = true := fun ht => by
    rcases hf_ro with h | heq
    · exact h
    · rw [heq]; exact ht
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.connected hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ :=
    (hrows.connected hslot hft).matched
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hgl : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last; exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hgl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let es : List (CallsEv Msg) := [ev1]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie)])) = _
    rw [← List.append_assoc, entries_snoc_icmp]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_snoc_icmp]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  -- The quote is outside the flight: the RFC 5927 check fails too.
  have houtside : ∀ (quoted_seq : U32) (pos : U64),
      ie.quotedSeq = some (UInt32.ofNat quoted_seq.val) →
      seq.lift_seq row.send.una quoted_seq = ok pos →
      (pos < row.send.una ∨ row.send.max ≤ pos) →
      ie.seqInFlight inc.agreed inc.proto = false := by
    intro quoted_seq pos hq hlift hout
    by_cases hsent : row.send.iss.val < row.send.max.val
    · obtain ⟨_, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hsent
      exact seqInFlight_eq_false_of_outside_lift huna_eq hnxt_eq hq
        (by have := hf_i.una_le_next; have := hf_i.next_le_max; have := hf_i.max_lt_limit; omega)
        (by have := hf_i.una_le_next; have := hf_i.next_le_max; omega)
        (span_of_room hf_i.send_room) hlift hout
    · have hnil := hrm.unsent_syn_no_syns hft (by have := hf_i.iss_le_una; have := hf_i.una_le_next; have := hf_i.next_le_max; omega)
      have hnone := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) inc.proto hnil.1
      unfold IcmpError.seqInFlight
      simp [hnone]
  have hsoft_quench : said = .Quench → ie.soft = false := by
    intro hq
    rw [hq] at reading
    obtain ⟨hv4, hk4⟩ := icmp_reading_quench msg v6 reading
    have h1 : ie.ipv6 = false := hv6_eq.symm.trans hv4
    have h2 : ie.type = 4 := hkind_eq.symm.trans hk4
    unfold IcmpError.soft
    simp [h1, h2]
  have hquiet : ie.soft = true → ie.seqInFlight inc.agreed (proj (entries inc.log)) = true →
      reportsOn tcpEndpointConfig (entries inc.log) = false := by
    intro hsoft hinf
    rcases hroute with ⟨hq, -, -⟩ | ⟨qs, pos, hq, hlift, hout, -, -⟩ | ⟨-, hoff, -, -⟩ | ⟨quiet, -, -, -⟩
    · rw [hsoft_quench hq] at hsoft; cases hsoft
    · rw [show proj (entries inc.log) = inc.proto from rfl, houtside qs pos hq hlift hout] at hinf
      cases hinf
    · have h7 := hrm.settings_sync.2.2.2.2.2.2.1
      rw [hoff] at h7; exact h7
    · rw [quiet] at hsoft; cases hsoft
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    by_cases hmtu : ∃ mtu, said = .TooBig mtu
    · rcases hroute with ⟨hq, -, -⟩ | ⟨qs, pos, hq, hlift, hout, -, -⟩ | ⟨hhs, -, -, -⟩ | ⟨-, reject, -, -⟩
      · obtain ⟨mtu, hm⟩ := hmtu; rw [hm] at hq; cases hq
      · exact icmpPathMtuOk_snoc_of_outside_flight oldPmtu t ie (houtside qs pos hq hlift hout)
      · obtain ⟨mtu, hm⟩ := hmtu; rw [hm] at hhs; rcases hhs with h0 | h0 <;> cases h0
      · exact icmpPathMtuOk_append_icmp oldPmtu t ie []
          (fun i ti err => by cases i <;> simp)
          (by
            have noFeedback : ∀ a pre limit, ie.pathMtuFeedback a pre limit = none :=
              reject
            dsimp only
            rw [noFeedback]
            intro ti limit
            simp)
    · exact icmpPathMtuOk_append_from_non_mtu_reading oldPmtu t ie []
        msg v6 reading (fun mtu hm => hmtu ⟨mtu, hm⟩) hv6_eq hkind_eq hcode_eq
        (by intro i ti err; cases i <;> simp) (by intro ti limit; simp)
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_quiet
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le hquiet pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact htrace'⟩
    rw [List.mem_append, List.mem_singleton] at hz
    rcases hz with h0 | rfl
    · exact hev_ok z h0
    · trivial
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    exact incReopens_snoc_same_proto init inc x1.ev hinc'_proto h0
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rw [← hpair_eq]; exact hqpair, ?_, fun _ hq => Option.some.inj hq.symm⟩
    unfold Holds; rw [hrec_tcb]
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl; simpa [totalOwn] using hfl
  have hstate_same :
      stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1) (awaitsAt nm (toHostLog l)) =
        recordAt cs (toHostLog l) nm := by
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub_d : (subLog nm (toHostLog l)).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub, hsub_d, inc', List.take_length]
    have htk : (inc.own ++ [x1.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
      rw [List.take_append]; simp
    rw [htk]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, proj, x1, Entry.event?]
    have hl1 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
      unfold HostForm.listens
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    have ha1 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
      unfold HostForm.activeOpen
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    simp [hp1, hl1, ha1]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [hthl]
    exact hostReads_snoc_existing_conn hreads nm x1 init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto, hrm.not_ended] at hend; cases hend)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ hq => Option.some.inj hq.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, OpensOk, Ev.openCall]⟩)
      hinc'_ok hev1 rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun nm' p' hne hp => by
        rw [hstate_same] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_singleton] at he0
    subst he0; rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  obtain ⟨prs, hprs_eq, hprs_nd, hprs_pend, hprs_mem⟩ := hRel.host_queue.pending_reports_match
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [es, ev1]),
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [es, ev1, x1, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [es, ev1, x1, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [row']⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ es)) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (· ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    rw [hthl]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn)]
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' :=
    { hrm with
      crossing_offers := by rw [hinc'_proto]; exact hrm.crossing_offers
      syn_sent_edge := hrm.syn_sent_edge
      syn_ack_ts_stamps := by rw [hinc'_proto]; exact hrm.syn_ack_ts_stamps
      syn_ack_ts_offer := syn_ack_ts_offer_of_append hrm rfl rfl rfl rfl (by rw [hinc'_proto]) (by rw [hinc'_proto]) ⟨_, hinc'_ent⟩
      stream_closed := hrm.stream_closed.append_eq rfl hinc'_ent
        (by intro e he; rw [List.mem_singleton] at he; subst he; trivial)
      unacked_rx_le := unackedRxLe_congr hrm.unacked_rx_le rfl rfl rfl rfl hinc'_proto
      syn_recv_crossing_offer := by rw [hinc'_proto]; exact hrm.syn_recv_crossing_offer
      in_names := (hnames_iff nm).mpr hrm.in_names
      settings_reads := by
        rw [hinc'_ent]
        exact settingsReads_of_append (by simp [Entry.setting]) rfl hrm.settings_reads
      not_ended := by rw [hinc'_proto]; exact hrm.not_ended
      path_room := by rw [hinc'_proto]; exact hrm.path_room
      not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
      no_abort_call := by rw [hinc'_ent, any_abortCall_snoc_icmp]; exact hrm.no_abort_call
      no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
      no_pending_obl := by rw [hinc'_ent]; exact hno'
      sent_le_now := by rw [hinc'_proto]; exact hrm.sent_le_now
      phase_eq := by rw [hinc'_proto]; exact hrm.phase_eq
      listening_eq := by rw [hinc'_ent, listening_snoc_icmp]; exact hrm.listening_eq
      listen_sync := fun hlis => by rw [hlis] at hft; exact False.elim hft
      syn_sent_syns := fun hss => by rw [hinc'_proto]; exact hrm.syn_sent_syns hss
      syn_recv_passive := fun hsr => by rw [hinc'_proto]; exact hrm.syn_recv_passive hsr
      syn_recv_listen_carried := fun hsr hop hftw => by
        have hph_ne : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
          show phase inc.agreed inc.proto ≠ .start
          have hsr0 : row.state = .SynReceived := hsr
          rw [hrm.phase_eq, rowPhase, hsr0]; intro h; cases h
        have hlc_eq : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
          show listenCarried inc.agreed (inc.carried ++ (inc.own ++ [x1.ev])) = _
          rw [← List.append_assoc]
          exact listenCarried_snoc_icmp_of_ne_start inc.agreed inc.log t ie hph_ne
        dsimp only; rw [hlc_eq, haw_eq]
        exact hrm.syn_recv_listen_carried hsr hop hftw
      agreed_scaling_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync hft0 hns
      syn_unacked_syn_acks := fun hft0 hu0 hns0 => by rw [hinc'_proto]; exact hrm.syn_unacked_syn_acks hft0 hu0 hns0
      agreed_sack_sync := fun hft0 hns htw => by rw [hinc'_proto]; exact hrm.agreed_sack_sync hft0 hns htw
      repair_sack_sync := hrm.repair_sack_sync
      live_sync := fun hft0 => by
        obtain ⟨a1, a2⟩ := hrm.live_sync hft0
        exact ⟨by rw [hinc'_ent, connectionLive_snoc_icmp]; exact a1,
               fun hss => by
                 show HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = false
                 rw [← List.append_assoc]; exact (listens_snoc_icmp _ t ie).trans (a2 hss)⟩
      state_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.state_sync hft0
      fin_called_iff := fun hft0 => by rw [hinc'_ent, any_closeCall_snoc_icmp]; exact hrm.fin_called_iff hft0
      fin_sent_iff := fun hft0 => by rw [hinc'_proto]; exact hrm.fin_sent_iff hft0
      snd_sync := fun hft0 hlt => by rw [hinc'_proto]; exact hrm.snd_sync hft0 hlt
      unsent_syn_no_syns := fun hft0 heq => by rw [hinc'_proto]; exact hrm.unsent_syn_no_syns hft0 heq
      rcv_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.rcv_sync hft0 hns
      rx_ack_window_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.rx_ack_window_sync hft0
      early_above_next := fun hft0 => hrm.early_above_next hft0
      rx_urgent_sync := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_snoc_icmp]; exact hrm.rx_urgent_sync hft0 hns hnf
      rx_urgent_floor := fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_snoc_icmp]; exact hrm.rx_urgent_floor hft0 hns hnf
      agreed_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_sync hft0 hns
      our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
      ts_sync := fun hft0 hon => by rw [hinc'_proto]; exact hrm.ts_sync hft0 hon
      settings_sync := by
        rw [hinc'_ent]
        have hlc : ∀ {α : Type} (p : UserCall → Option α),
            lastCall (entries inc.log ++ [.icmp t ie]) p = lastCall (entries inc.log) p :=
          fun p => lastCall_snoc_icmp (entries inc.log) t ie p
        simpa [row', nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
          ttlNow, openedPassively, hlc] using hrm.settings_sync
      cubic_sync := fun four notTimeWait active => by
        rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent, cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        exact hrm.cubic_sync four notTimeWait active
      cong_sync := fun hft0 hest => by
        rw [hinc'_proto] at hest
        have previous := hrm.cong_sync hft0 hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
        have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie]
          c14 hinc'_ent rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
          (fun j x m hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
          (fun j t' cv' pc' hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
        refine ⟨by rw [hinc'_ent, congestionNow_snoc_icmp]; exact c1,
          c2, c3,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c4,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c5,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c6,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c7,
          fun ep hep => by
            rw [hinc'_ent, lossEpisode_snoc_icmp] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hinc'_ent]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie])
              (fun e he s n h => by subst h; simp at he)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
          by rw [hinc'_ent, rtoRecoveryPoint_snoc_icmp]; exact c9,
          by rw [hinc'_proto]; exact c10,
          by rw [hinc'_proto]; exact c11,
          by rw [hinc'_ent, lossEpisode_snoc_icmp]; exact c12,
          fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc hstay => ?_, hrep⟩
        rw [hinc'_ent] at hi0 hget hss hstay ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
        rw [getElem?_snoc_lt hi0_lt] at hget
        rw [take_snoc_le _ _ (by omega)] at hss
        have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
        dsimp only [inc', row'] at hres ⊢
        refine ⟨fun h => Eq.trans ?_ (hres.1 h), fun h => ?_⟩
        · apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
        · rw [maxSmss_snoc_icmp (entries inc.log) t ie i0 hi0_lt]
          refine Nat.le_trans (Nat.le_of_eq ?_) (hres.2 h)
          apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
      ecn_sync := fun hft0 => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft0
        refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
          by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
          by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
          by rw [hinc'_ent, reducedThisWindow_snoc_icmp]; exact e7,
          fun hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt => ?_,
          by
            rw [hinc'_ent, hinc'_proto, TcpLayerTopInv.MarkerCovers,
              TcpLayerTopInv.lro_snoc_other _ _ (.icmp _ _) trivial,
              TcpLayerTopInv.sentNew_snoc_other _ _ (.icmp _ _) (fun _ _ h => by cases h)]
            exact e10⟩
        rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_snoc_ne hi0 (by intro h0; cases h0)
        rw [getElem?_snoc_lt hi0_lt] at hi0
        rw [take_snoc_le _ _ (by omega)] at hmay hnr hc0
        rw [rtoAtReaction_snoc_icmp _ _ _ _ _ hi0_lt]
        exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
          (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_snoc_lt hj]))
      owed_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.owed_sync hft0
      syn_ack_peer_sync := fun hft0 hsr huna => by rw [hinc'_proto]; exact hrm.syn_ack_peer_sync hft0 hsr huna
      ecn_setup_syn_ack := fun hft0 hecn huna => by rw [hinc'_proto]; exact hrm.ecn_setup_syn_ack hft0 hecn huna
      urgent_sync := fun hft0 => by
        rw [hinc'_proto, hinc'_ent, urgentEndOffset_snoc_icmp]; exact hrm.urgent_sync hft0
      alive_sync := fun hft0 => by rw [hinc'_proto]; exact hrm.alive_sync hft0
      ack_owed_read := fun hft0 hns hao h0 hno => by
        rw [hinc'_proto] at h0 hno
        rw [hinc'_ent]
        exact readSinceAck_append (by simp [AckSend]) (hrm.ack_owed_read hft0 hns hao h0 hno)
      ack_allowance_sync := fun hft0 hns => by rw [hinc'_proto]; exact hrm.ack_allowance_sync hft0 hns
      probe_at_sync := by rw [hinc'_proto]; exact hrm.probe_at_sync
      retrans_sync := fun hft0 hlt => by
        obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft (by have := hf_i.iss_le_una; have h0 : row.send.una.val < row.send.max.val := hlt; omega)
        have hout := outstanding_una_of_snd_sync hiss_eq huna_eq hnxt_eq hlt (span_of_room hf_i.send_room)
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt
        refine ⟨by rw [hinc'_ent, stalledSince_snoc_icmp _ _ _ _ _ hout]; exact r1,
          r2,
          fun hw0 => by
            rw [hinc'_ent, TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ _ _ (by intro _ _ h; cases h) (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)
              (probeTransmissions_snoc_icmp _ _ _ _ _ hout)]
            exact r3 hw0,
          fun hr1 hron => by
            rw [hinc'_ent] at hron ⊢
            have hron0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
              unfold reportsOn settingsNow at hron ⊢
              rwa [Settings.read_append] at hron
            obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hr1 hron0
            have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
            exact ⟨k, tk, TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
                (fun _ he => by rw [List.mem_singleton] at he; subst he; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩) hss,
              by rw [take_snoc_le _ _ (by omega)]; exact hreach,
              by rwa [getElem?_snoc_lt hklt]⟩⟩
      rto_sync := fun hft0 => by
        rw [hinc'_ent, rtoAfter_snoc_icmp]; exact hrm.rto_sync hft0
      retrans_timer_ge_lastSend := fun hft0 hne hlt => by
        rw [hinc'_ent, lastSend_snoc_icmp]; exact hrm.retrans_timer_ge_lastSend hft0 hne hlt
      last_send_rto := fun hft0 he y t0 r0 hout hls => by
        rw [hinc'_ent, lastSend_snoc_icmp] at hls
        rw [hinc'_ent, rtoAfter_snoc_icmp]
        rw [hinc'_proto] at he hout
        exact hrm.last_send_rto hft0 he y t0 r0 hout hls
      karn_sync := fun hft0 => by
        obtain ⟨k1, k2, k3⟩ := hrm.karn_sync hft0
        rw [hinc'_ent]
        refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hss honce y hy1 hy2 hocc => ?_,
          fun hk3a => k3 hk3a⟩
        · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
          exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_snoc_lt hi0], hs_at,
            by rwa [take_snoc_le _ _ (by omega)],
            (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0 s0).mpr honce, hocc⟩
        · have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
          rw [getElem?_snoc_lt hi0_lt] at hget
          rw [take_snoc_le _ _ (by omega)] at hss
          have honce' := (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0_lt s0).mp honce
          rcases k2 hoff hnf i0 s0 n0 hi0_lt hget hss honce' y hy1 hy2 hocc with
            ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
          · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt]⟩
          · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt], ?_⟩
            cases ek with
            | lossDetected _ _ | timerExpired _ => exact hm
            | sent z m =>
              rw [take_snoc_le _ _ (by omega)]; exact hm
            | _ => exact hm
      sent_before := fun hft0 => by rw [hinc'_proto]; exact hrm.sent_before hft0
      written_eq := fun hft0 => by rw [hinc'_ent, written_snoc_icmp, sentNew_snoc_icmp]; exact hrm.written_eq hft0
      send_buf_bytes := fun hft0 => by rw [hinc'_ent, sendStream_snoc_icmp]; exact hrm.send_buf_bytes hft0
      recv_buf_bytes := fun hft0 hns => by rw [hinc'_ent, hinc'_proto, receivedStream_snoc_icmp]; exact hrm.recv_buf_bytes hft0 hns
      recv_early_bytes := fun hft0 hns => by rw [hinc'_proto]; exact hrm.recv_early_bytes hft0 hns }
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        rw [haw_eq]
        exact hm.syn_recv_listen_carried received passive restored }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      syn_recv_listen_carried := fun received passive restored => by
        have carried := hm.syn_recv_listen_carried received passive restored
        rw [haw_eq] at carried
        exact carried }
  have hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) :=
    { key_eq := hf_k.trans hRel.clock_inv.key_eq, non_decreasing := hnd',
      clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff],
      host_time_le := fun e0 he0 ta hta => by
        rw [hf_clk]
        rw [hthl, List.mem_append, List.mem_singleton] at he0
        rcases he0 with hm | rfl
        · exact Nat.le_trans (hRel.clock_inv.host_time_le e0 hm ta hta) hclk_le
        · simp only [x1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
      owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn hp => by rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hp
      deferred_clock := fun hne => by
        rw [hf_da, hf_clk]; exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
      row_now_le := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
      row_ecn_hold_clock := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl hclk_le
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
      row_fresh_isn := fun j rj hsj => by
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_fresh_isn at_ row hslot).of_frame id rfl rfl rfl rfl rfl hclk_le
        · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le }
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            exact ⟨at_, row', ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrst, hm⟩
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h6 at_ row ends0 sq tos hop tsp tsv tse hslot hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hst, hcd⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged at_ row hslot hne hcd)
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
      deferred_tw_live := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · deferred_tw (hRel.host_queue.deferred_tw_live at_ row hslot hne hcd)
        · deferred_tw (hRel.host_queue.deferred_tw_live j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf j rj hsj => by
        have hf0 := hrep_owed_imp hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.reports_owed_sound hf0 at_ row hslot
        · exact hRel.host_queue.reports_owed_sound hf0 j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        rw [hrep_eq]
        refine ⟨prs, hprs_eq, hprs_nd, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hprs_pend at_ row hslot
          · exact hprs_pend j rj hsj
        · intro n r0; rw [hprs_mem n r0]; constructor
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            by_cases hja : j = at_
            · subst j
              obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrp⟩
            · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨at_, row, hslot, hid, hrp⟩
            · exact ⟨j, rj, hsj, hid, hrp⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hlistenClean : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c0 ∈ cs' n,
      nextStart c0.toConn = .listen → proj (entries (startPrefix c0.agreed c0.log)) = [] := by
    intro n named c0 member next
    have oldNamed := (hnames_iff n).mp named
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hrows.listen_start_clean nm oldNamed c0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · have nextSame : nextStart inc'.toConn = nextStart inc.toConn := by
          unfold nextStart
          rw [show inc'.toConn.proto = inc.toConn.proto from hinc'_proto]
        rw [Uniq.startPrefix_proj_protoRel (a₁ := inc'.agreed) (a₂ := inc.agreed)
          (l₁ := inc'.log) (l₂ := inc.log) (Or.inl hinc'_proto)]
        exact hrows.listen_start_clean nm oldNamed inc hinc_mem (nextSame ▸ next)
    · simp only [cs', same, ↓reduceIte] at member
      exact hrows.listen_start_clean n oldNamed c0 member next
  have hRows' : RowsInv mem laws config key s' cs' (l ++ es) :=
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
      listen_start_clean := hlistenClean
      gen_mono := fun j rj g hsj hmem => by
        rw [hnames_iff] at hmem
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono j rj g hsj hmem
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.cold_mask_sound at_ row hslot
        · exact hrows.cold_mask_sound j rj hsj
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_reset at_ row hslot hne
        · exact hrows.live_no_reset j rj hsj hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.live_no_close_report at_ row hslot hne
        · exact hrows.live_no_close_report j rj hsj hne
      est_fin_none := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_fin_none at_ row hslot
        · exact hrows.est_fin_none j rj hsj
      est_recv_fin := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.est_recv_fin at_ row hslot
        · exact hrows.est_recv_fin j rj hsj
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq j rj hsj
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf j rj hsj
      syn_una_iss_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.syn_una_iss_sync at_ row hslot hft0
        · exact hrows.syn_una_iss_sync j rj hsj hft0
      ts_offset_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.ts_offset_sync at_ row hslot hft0
        · exact hrows.ts_offset_sync j rj hsj hft0
      receive_shift_sync := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.receive_shift_sync at_ row hslot hft0
        · exact hrows.receive_shift_sync j rj hsj hft0
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.pre_sync_clean at_ row hslot
        · exact hrows.pre_sync_clean j rj hsj
      send_max_le_buf := fun j rj hsj hft0 => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hrows.send_max_le_buf at_ row hslot hft0
        · exact hrows.send_max_le_buf j rj hsj hft0
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
          · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        rw [hnames_iff] at hn
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
          · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · refine { hwf_i with
            closed := fun hcl => absurd hcl hne_cl
            listener := fun hl => by rw [hl] at hft; exact False.elim hft
            connected := fun _ => by
                have f1 := hf_i.iss_min
                have f2 := hf_i.iss_le_una
                have f3 := hf_i.una_le_next
                have f4 := hf_i.next_le_max
                have f5 := hf_i.max_lt_limit
                have f6 := hf_i.send_room
                have f7 := hf_i.send_window_limit
                have f8 := hf_i.max_window_limit
                have f9 := hf_i.send_shift_le
                have f10 := hf_i.receive_shift_le
                have f11 := hf_i.irs_min
                have f12 := hf_i.irs_le_next
                have f13 := hf_i.next_le_edge
                have f14 := hf_i.window_limit
                have f15 := hf_i.window_fits_shift
                have f16 := hf_i.edge_lt_limit
                have f17 := hf_i.config_valid
                have f18 := hf_i.estimate_bounded
                have f19 := hf_i.rto_min
                have f20 := hf_i.rto_max
                have f21 := hf_i.keep_alive_from
                have f22 := hf_i.una_since
                have f23 := hf_i.outstanding_since
                have f24 := hf_i.last_heard
                have f25 := hf_i.tx_checksum_mtu
                have f26 := hf_i.congestion_wf
                have f27 := hf_i.fin_sent
                have f28 := hf_i.window_storage
                have f29 := hf_i.probe_since
                exact { hf_i with
                    matched := ⟨inc', by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm', hgen_pos⟩ } }
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine { hwf with
              listener := ?_
              connected := ?_ }
          · intro hl; obtain ⟨hw, c0, hgl, hm, hgp⟩ := hwf.listener hl
            exact ⟨hw, c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft0
            obtain ⟨c0, hgl, hm, hgp⟩ := (hwf.connected hft0).matched
            exact { hwf.connected hft0 with
                matched := ⟨c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩ }
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        rw [hnames_iff] at hn
        have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hi
            · exact False.elim (hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩)
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_j, hid, hm_j⟩
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            subst hid
            simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · have hlink := hrec_nm.2.1; rw [hcs_nm, List.map_append, List.map_singleton] at hlink
              have hend_init : ∀ (bef : Option (Conn Msg)) (xs0 : List (Conn Msg)) (z : Conn Msg),
                  Linked bef (xs0 ++ [z]) → ∀ a ∈ xs0, ended a.proto = true := by
                intro bef xs0 z hl
                induction xs0 generalizing bef with
                | nil => intro _ ha; cases ha
                | cons u us ih =>
                  cases us with
                  | nil => simp only [List.cons_append, List.nil_append, Linked] at hl; intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                  | cons v vs => simp only [List.cons_append, Linked] at hl; intro a ha; rcases List.mem_cons.mp ha with rfl | hr; exact hl.1.1; exact ih (some u) hl.2 a hr
              have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn (List.mem_map.mpr ⟨c0, hi, rfl⟩)
              exact absurd he (by simp [Inc.toConn, hm_j.not_ended])
            · exact hnot_own ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne_cl, rfl, hrm'⟩
          · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
              hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hja hsj) hm_j⟩
        obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
        refine ⟨hend, hrest, fun hrec' => ?_⟩
        rw [hlat_eq] at hrec'
        have hht' : ∀ e0 ∈ toHostLog (l ++ es), ∀ ta, e0.time = some ta → ta ≤ t := fun e0 he0 ta hta => by
          have := hClk'.host_time_le e0 he0 ta hta; rwa [hf_clk, ← ht_eq_eff] at this
        have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff n).mpr hn)
          (fun c1 hc1 y m hcar => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc1
              rcases hc1 with hi | rfl
              · exact hrows.reopen_no_syn_data nm hn c1 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
              · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
            · simp only [cs', hnn, ↓reduceIte] at hc1; exact hrows.reopen_no_syn_data n hn c1 hc1 y m hcar)
          (hlistenClean n ((hnames_iff n).mpr hn)) hc0
          (fun hnc => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
              · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hrows.all_syns_ws n hn c0 hc0 hnc)
        obtain ⟨net0, _, htr0, _⟩ := hrest
        exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact absurd rfl hne
          · exact hrows.unique_tcb at_ i2 row r2 hne hslot hs2 hft1 hft2
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact hrows.unique_tcb i1 at_ r1 row hne hs1 hslot hft1 hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rw [hl1] at hft; exact False.elim hft
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · rw [hl2] at hft; exact False.elim hft
          · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hftw
          have hinit_eq : init = pre ++ [prev] := by
            have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
              rw [← hcs_nm, hcs_eq]; simp [List.append_assoc]
            exact List.append_cancel_right h1
          refine ⟨state, reopened, sv, pre, prev, saved, ?_, ?_, by reopen_seat bodySeat⟩
          · simp [cs', show slotRecordId at_ row' = nm from rfl, hinit_eq, List.append_assoc]
          · change TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv row.settings
              row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length
              row.now.val
            unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
            rw [show inc'.pair = inc.pair from rfl, hinc'_ent]
            have foldSame : ∀ initial : Settings,
                Settings.read initial (entries inc.log ++ [.icmp t ie]) =
                  Settings.read initial (entries inc.log) := by
              intro initial
              rw [Settings.read_append]
              rfl
            have observers :
                nagleOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    nagleOn tcpEndpointConfig (entries inc.log) ∧
                cubicOn (entries inc.log ++ [.icmp t ie]) =
                    cubicOn (entries inc.log) ∧
                r2Now tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    r2Now tcpEndpointConfig (entries inc.log) ∧
                userTimeoutNow (entries inc.log ++ [.icmp t ie]) =
                    userTimeoutNow (entries inc.log) ∧
                keepAliveNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    keepAliveNow tcpEndpointConfig (entries inc.log) ∧
                reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    reportsOn tcpEndpointConfig (entries inc.log) ∧
                diffservNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    diffservNow tcpEndpointConfig (entries inc.log) ∧
                ttlNow tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
                    ttlNow tcpEndpointConfig (entries inc.log) := by
              simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
                diffservNow, ttlNow, settingsNow, foldSame, lastCall_snoc_icmp, and_self]
            obtain ⟨nagle, cubic, r2, ut, ka, reports, diffserv, ttl⟩ := observers
            rw [nagle, cubic, r2, ut, ka, reports, diffserv, ttl]
            exact body
        · obtain ⟨state, reopened, sv, pre, prev, saved, hcs_eq, body, bodySeat⟩ :=
            hrows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨state, reopened, sv, pre, prev, saved,
            by simp [cs', hslot_ne_nm j rj hja ha0.1, hcs_eq], body, bodySeat⟩ }
  have hNb' : NotBeforeInv mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.rto_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.persist_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hnb.persist_at_una at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono
            (by rw [hf_clk]; exact hclk_le)
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto]; exact hnb.time_wait_exact at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.time_wait_only at_ row hslot hntw
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.user_timeout_valid at_ row hslot hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hne; exact hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hdue.owed_conn_replies j rj c0 ha0 hne
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hdue.active_open_syn_due at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at heo
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed at_ row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
          dsimp only [row']
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · have h0 := hdue.unacked_retransmit_armed at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hlt
          dsimp only [row']
          exact h0.imp id (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hdue.zwp_armed at_ row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw hlen
          dsimp only [row']
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha queued acknowledged empty hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ queued acknowledged empty hfree
        · exact hdue.fin_queued_ready j rj c0 ha0 queued acknowledged empty hfree
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hdue.pending_reset_tracked at_ row hslot hnr
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd (show NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
              inc'.start.isReopened by rw [hinc'_ent]; exact hno') hnp
        · obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 ha0 hnp
          exact ⟨hp1, hrep_owed_true hp2⟩ }
  have hRel' : TcpTopRel mem laws config key s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hRel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
      no_rtt_cleared := by
        rw [hthl]
        exact hRel.no_rtt_cleared.append (NoRttClearLog.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hthl]
        exact hRel.open_first.append (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_singleton] at he0
    subst he0
    (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, x1,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (by rw [hf_clk, ht_eq_eff])
      ?_ ?_ ?_ hKept'.allowed.2.2.2.2.1
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · rw [hinc'_proto]; exact ackDeadlinesOkCalls_append_right (hack_l nm hn inc hinc_mem)
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      have hc0_old : c0 ∈ cs n := by
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hi
          · rw [hinc'_proto, hrm.not_ended] at hend; cases hend
        · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
      have hna_old : ¬ ActiveRowOwns mem laws s l n c0 := by
        rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
      exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
      · rw [hinc'_proto] at hidx hna
        rcases hlive_l at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ idx rx hidx hna with
          ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, by rwa [hinc'_proto], htm.imp id ackDeferredBelow_append_right, by rwa [hinc'_proto]⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
      · rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  have hStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs s' (l ++ es) := by
    refine ⟨cs', hreads', hRows', hNb', hDue', fun hrec => ?_⟩
    intro j rj hsj
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · have old := hrec at_ row hslot
      rw [hcs_nm] at old
      simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      exact TcpLayerTopRowsInvPlus.LastRecords.snoc
        (rowRecords_of_icmp_note ch se row.reports old.snoc_last rfl (Or.inl ⟨t, ie, rfl⟩) rfl
          hinc'_ent (fun _ _ h => nomatch h))
        (old.saved.of_snoc (TcpLayerTopRowsInvPlus.ReopenKept.of_same rfl rfl))
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte]
      exact hrec j rj hsj
  exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_done harr hRel' hStep hAt hOT

#print axioms arrive_icmp_matched_quiet

end TcpLayerTopHandshakeArriveIcmp
