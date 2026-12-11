import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Closed
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Opening
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Trace.EndpointTraceUntimedSnocIcmpClosedAbort
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveIcmpEnd: case 5: a hard ICMP error in SYN-SENT in flight (user.Conn.abort) -/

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
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey}
open TcpLayerScoreboard (ok_inj)

/-! ## Case 5: Hard ICMP in `SynSent`, in-flight (`user.Conn.abort`) -/

variable {M Bf Rn Rw Ow : Type}

theorem arrive_icmp_abort_syn_sent {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (quoted_seq : U32) (pos : U64)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hnsyn : row.send.max ≠ row.send.iss)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    (hhard_msg :
      (v6 = false ∧ msg.kind.val = 3 ∧ (msg.code.val = 2 ∨ msg.code.val = 3)) ∨
      (v6 = true ∧ msg.kind.val = 1 ∧ (msg.code.val = 1 ∨ msg.code.val = 4)))
    (hlift : seq.lift_seq row.send.una quoted_seq = ok pos)
    (huna_le : row.send.una.val ≤ pos.val)
    (hpos_lt : pos.val < row.send.max.val)
    (rs : conn.ReopenState) (hftwf : rs.from_tw = false)
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = if row.reports.pending then true else s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        if j = at_ then ok (some (synSentAbortedRow row rs))
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Error p e)) := by
  let row2 : conn.Conn Bf Rn :=
    synSentAbortedRow row rs
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right (callTime now) (r.latest l)
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
  have hne_cl : row.state ≠ .Closed := by rw [hst]; intro hc; cases hc
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.connected hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ :=
    (hrows.connected hslot hft).matched
  have hrst_none : row.reset = conn.Reset.None := hrows.live_no_reset at_ row hslot hne_cl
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
  let x2 : Tagged Msg := ⟨none, none, .entry (.wire (.closed t .abort))⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let ev2 : CallsEv Msg := .host (.conn nm x2)
  let es : List (CallsEv Msg) := [ev1, ev2]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1, .conn nm x2] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie, .wire (.closed t .abort)] := by
    show entries (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    rfl
  have hinc'_proto : inc'.proto = inc.proto ++ [.closed t .abort] := by
    show proj (entries inc'.log) = _
    rw [hinc'_ent, proj_append2_icmp_closed]; rfl
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hhard_ie : ie.hard = true := by
    unfold IcmpError.hard
    rw [← hv6_eq, ← hkind_eq, ← hcode_eq]
    rcases hhard_msg with ⟨hv6, hk3, hc23⟩ | ⟨hv6, hk1, hc14⟩
    · rw [hv6, hk3]; rcases hc23 with hc | hc <;> simp [hc]
    · rw [hv6, hk1]; rcases hc14 with hc | hc <;> simp [hc]
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    have h1 := hf_i.iss_le_una; have hne_v : row.send.max.val ≠ row.send.iss.val := fun hv => hnsyn (UScalar.eq_of_val_eq hv)
    omega
  obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt_max
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hinf : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [hiss_eq]; rfl) huna_eq hnxt_eq hqseq
      (by have := hf_i.iss_min; have := hf_i.iss_le_una; omega)
      (by have := hf_i.una_le_next; have := hf_i.next_le_max; have := hf_i.max_lt_limit; omega)
      (span_of_room hf_i.send_room) hlift huna_le hpos_lt
  have hphase_ss : phase inc.agreed inc.proto = .synSent := by
    rw [hrm.phase_eq]; simp [rowPhase, hst, hiss_lt_max]
  have hnla : lastAck inc.agreed inc.proto = false := by
    have := (hrm.state_sync hft).2.2.1; simp [hst] at this; exact this
  have hntw : timeWait inc.agreed inc.proto = false := by
    have := (hrm.state_sync hft).1; simp [hst] at this; exact this
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t .abort)]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    have noFeedback : ∀ limit, ie.pathMtuFeedback inc.agreed (proj (entries inc.log)) limit = none := by
      intro limit
      apply icmpPathMtuFeedback_none_of_non_mtu
      · rw [← hv6_eq, ← hkind_eq]
        rcases hhard_msg with ⟨v4, _, _⟩ | ⟨_, v6kind, _⟩
        · simp [v4]
        · simp [v6kind]
      · rw [← hv6_eq, ← hkind_eq, ← hcode_eq]
        rcases hhard_msg with ⟨_, _, code⟩ | ⟨v6, _, _⟩
        · rcases code with code | code <;> simp [code]
        · simp [v6]
    apply icmpPathMtuOk_append_icmp oldPmtu t ie [.wire (.closed t .abort)]
    · intro i ti err; cases i <;> simp [List.getElem?_cons_succ]
    · dsimp only
      rw [noFeedback]
      intro ti limit
      simp
  obtain ⟨htrace', hno', hend', howed', hpab', hret', hact'⟩ :=
    endpointTraceUntimed_snoc_icmp_closed_abort
      (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le
      hhard_ie hinf hrm.not_ended hrm.not_awaiting_rst hphase_ss hnla hntw pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact_flag htrace'⟩
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
    rcases hz with h0 | rfl | rfl
    · exact hev_ok z h0
    · trivial
    · trivial
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hrec_nm.2.2.2.2.2.1
    rw [hcs_nm] at hlen; simpa [totalOwn] using hlen
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases named : n = nm
    · subst n
      rw [show cs' nm = init ++ [inc'] by simp [cs'], hcs_nm]
      exact TcpLayerTopTimersTickReads.current_key_extendMany inc [x1.ev, x2.ev] init _
        (by rw [← show (subLog nm (toHostLog l)).length =
          TcpLayerTopRecoverable.total init + inc.own.length by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]; rfl]
            exact TcpLayerTopRecoverable.subLog_take_length_le nm (toHostLog l) i)
    · simp [cs', named]
  have ordinary : ∀ n x u, HostEv.conn n x ∈ ([.conn nm x1, .conn nm x2] : List (HostEv Msg)) →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with eq | eq <;> obtain ⟨_, rfl⟩ := HostEv.conn.inj eq <;>
      simp [x1, x2]
  have contextual : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l ++ [.conn nm x1, .conn nm x2]) cs' nm inc')
      (hostHandedOff (toHostLog l ++ [.conn nm x1, .conn nm x2]) cs' nm inc') := by
    refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive hcs_nm (by simp [cs'])
      hrec_nm rfl rfl rfl rfl rfl (by intro r m; simp [x1, x2, entries])
      hrows.handOffs_complete ?_ currentFrame hinc'_ok
    intro j donor x time y outside atIndex closes next
    rw [List.getElem?_append_right outside] at atIndex
    exact (ordinary donor x time (List.mem_of_getElem? atIndex) closes).elim
  have hrec_self_tcbs : (recordAt cs (toHostLog l) nm).tcbs = [inc.pair] := by
    unfold recordAt; rw [hcs_nm, htot]
    have hcur : current (init ++ [inc]) (totalOwn (init ++ [inc])) = some (inc, inc.log) := by
      rw [current_append_right init [inc] (by simp) (by rw [totalOwn_append]; omega)]
      simp [current, totalOwn_append, totalOwn_cons, totalOwn_nil, Conn.log]
    unfold stateOf; rw [hcur]
    have hne : ended (proj (entries inc.log)) = false := hrm.not_ended
    have hph : phase inc.agreed (proj (entries inc.log)) = .synSent := hphase_ss
    simp [hne, hph]
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rwa [← hpair_eq], ?_, fun _ h => Option.some.inj h.symm⟩
    unfold Holds; exact hrec_self_tcbs
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    refine incReopens_append_icmp_close init inc t ie .abort (by decide) hnet
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hinc'_proto, show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact htrace'.2.2.2.2.1)
      (fun r0 hr0 last hlast => ?_)
    have hr0_mem : r0 ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hr0
    have hent_r0 := inc_entries_time_le hreads hrm.in_names hr0_mem hht_le
    have hlast_mem : last ∈ r0.proto := List.mem_of_getLast? hlast
    have hmem_e : ∃ e0 ∈ entries r0.log, e0.time = last.time := by
      have hgo : ∀ (tr0 : List (Entry Msg)) (ev0 : Event), ev0 ∈ proj tr0 → ∃ e0 ∈ tr0, e0.time = ev0.time := by
        intro tr0; induction tr0 with
        | nil => intro _ h0; simp [proj] at h0
        | cons a rest ih =>
          intro ev0 h0; simp only [proj, List.filterMap_cons] at h0
          cases ha : a.event? with
          | none => rw [ha] at h0; obtain ⟨e0, he0, ht0⟩ := ih ev0 h0; exact ⟨e0, List.mem_cons_of_mem _ he0, ht0⟩
          | some av =>
            rw [ha] at h0; rcases List.mem_cons.mp h0 with rfl | hr
            · refine ⟨a, List.mem_cons_self, ?_⟩
              cases a with
              | wire _ | sent _ _ | received _ _ =>
                simp [Entry.event?] at ha
                subst ha
                rfl
              | user _ uc =>
                cases uc with
                | close => simp [Entry.event?] at ha; subst ha; rfl
                | _ => simp [Entry.event?] at ha
              | _ => simp [Entry.event?] at ha
            · obtain ⟨e0, he0, ht0⟩ := ih ev0 hr; exact ⟨e0, List.mem_cons_of_mem _ he0, ht0⟩
      exact hgo (entries r0.log) last hlast_mem
    obtain ⟨e0, he0, ht0⟩ := hmem_e
    rw [← ht0]; exact hent_r0 e0 he0
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
    rw [hthl]
    refine hostReads_append2_existing_conn hreads nm x1 x2 init inc hrm.in_names hcs_nm
      (fun _ => by
        show nextStart inc'.toConn = .fresh
        unfold nextStart; rw [show inc'.toConn.proto = inc'.proto from rfl, hinc'_proto]; simp)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ h => Option.some.inj h.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, Ev.openCall, OpensOk]⟩)
      (by unfold TagOk Fits; refine ⟨fun _ h => by simp [x2] at h, fun h => by simp [x2, Ev.addressed] at h,
            fun _ _ _ h => by simp [x2, Ev.ends] at h, by simp [x2, Ev.openCall, OpensOk]⟩)
      hrows.handOffs_complete (by intro u; simp [x1]) (by intro u; simp [x2])
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by change (sndState inc'.agreed inc'.proto).iss = _; rw [hinc'_proto, sndState_snoc_closed]))
      contextual hev1 (fun _ _ => trivial) rfl rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun a ha ta tb hta htb => by
        simp only [x2, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun t1 t2 h1 h2 => by
        simp only [x1, x2, Ev.time, Entry.time, Option.some.injEq] at h1 h2; subst h1; subst h2; exact Nat.le_refl _)
      (fun nm' p0 hne hp1 => by
        have hst1 : (stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1) (awaitsAt nm (toHostLog l))).tcbs = [inc.pair] := by
          rw [htot]; unfold stateOf
          rw [current_append_right init [inc'] (by simp) (by rw [totalOwn_append]; omega)]
          have hsub1 : totalOwn (init ++ [inc]) + 1 - totalOwn init = inc.own.length + 1 := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          simp only [current, hsub1]
          have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
            rw [List.take_append]; simp
          rw [show inc'.own = inc.own ++ [x1.ev, x2.ev] from rfl, htk]
          have hp_eq : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = inc.proto := by
            rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
            simp only [entries, proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
              Entry.event?, x1, List.append_nil]; rfl
          have hl_eq : listens (inc.carried ++ (inc.own ++ [x1.ev])) = listens inc.log := by
            unfold HostForm.listens
            rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
            unfold lastCall; rw [List.reverse_append, List.filterMap_append]; rfl
          simp [inc', hp_eq, hrm.not_ended, hphase_ss]
        rw [hst1] at hp1
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p0 (Ne.symm hne)
        rw [List.take_length] at hu
        exact hu (by rw [hrec_self_tcbs]; exact hp1))
      (fun nm' p0 _ hp2 => by
        have hst2 : (stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 2) (awaitsAt nm (toHostLog l))).tcbs = [] := by
          rw [htot]; unfold stateOf
          rw [current_append_right init [inc'] (by simp) (by rw [totalOwn_append]; omega)]
          have hsub2 : totalOwn (init ++ [inc]) + 2 - totalOwn init = inc'.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; simp [inc']; omega
          simp only [current, hsub2, List.take_length]
          have hend_c : ended (proj (entries (inc'.carried ++ inc'.own))) = true := by
            show ended inc'.proto = true; rw [hinc'_proto]; exact ResetProgress.ended_append _ _ |>.trans (by simp)
          simp [hend_c]
        rw [hst2] at hp2; simp at hp2)
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_append2 hRel.clock_inv.non_decreasing rfl rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have noUnmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ es) (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
    intro ev member time error eq
    subst ev
    simp [es, ev1, ev2, x1, x2] at member
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    obtain ⟨_, h2, h3, -⟩ := hRel.kept.allowed
    refine ⟨⟨⟨cs', hreads'⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd', noUnmatched,
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, x2, xs, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading, ie]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, x2, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [es, ev1, ev2, x1, x2, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [es, ev1, ev2, x1, x2, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; simp only [names, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h0 | rfl | rfl)
      · exact h0
      · exact hrm.in_names
      · exact hrm.in_names
    · exact Or.inl
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (at_ = j ∧ row2 = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [row2]⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    have hsp : toHostLog l ++ [HostEv.conn nm x1, HostEv.conn nm x2] =
        (toHostLog l ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
    rw [hthl, hsp]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x2 rfl, awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other : ∀ n rj c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n rj c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n rj c0 := fun n rj c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      passive_binding_sync := by rw [haw_eq]; exact hm.passive_binding_sync
      syn_recv_listen_carried := by
        intro hs hp
        dsimp only
        rw [haw_eq]
        exact hm.syn_recv_listen_carried hs hp
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩ }
  have hrm_other_back : ∀ n rj c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n rj c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n rj c0 := fun n rj c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [haw_eq] at h'; exact h'
      syn_recv_listen_carried := by
        intro hs hp
        have carried := hm.syn_recv_listen_carried hs hp
        dsimp only at carried ⊢
        rw [haw_eq] at carried
        exact carried
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩ }
  have hact_other : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ es) j rj c0 →
      j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0 := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · exact absurd rfl hne
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hcm_bits := cold_mask_clear_deferred_bits row.cold_mask
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey s' (l ++ es) := by
    refine hRel.clock_inv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hf_clk]; exact hclk_le
    · clock_rest
      case clock_lt_far => rw [hf_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => rw [hf_clk, hlat_eq, ht_eq_eff]
      case host_time_le =>
        intro e0 he0 ta hta
        rw [hthl, List.mem_append, List.mem_cons, List.mem_singleton] at he0
        rw [hf_clk, ← ht_eq_eff]
        rcases he0 with h0 | rfl | rfl
        · exact hht_le e0 h0 ta hta
        · simp only [HostEv.time, x1, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta]
        · simp only [HostEv.time, x2, Ev.time, Entry.time, Event.time, Option.some.injEq] at hta; rw [← hta]
      case row_now_le =>
        intro j rj hsj
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
      case row_ecn_hold_clock =>
        intro j rj hsj
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact EcnHoldClock.of_closed rfl
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
      case row_fresh_isn =>
        intro j rj hsj
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact FreshIsnClock.of_closed rfl
        · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [HostOwedMatch, howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            rw [hrst_none] at hrst; cases hrst
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [show row2.reset = row.reset from rfl, hrst_none] at hrst; cases hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst', hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hst'
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst', hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hne
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
      deferred_tw_live := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hne
        · deferred_tw (hRel.host_queue.deferred_tw_live j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf j rj hsj => by
        rw [hf_ro] at hf
        have hpend_f : row.reports.pending = false := by
          cases hp0 : row.reports.pending <;> simp [hp0] at hf ⊢
        have hro_f : s.reports_owed = false := by simpa [hpend_f] using hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hpend_f
        · exact hRel.host_queue.reports_owed_sound hro_f j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        rw [hrep_eq]
        obtain ⟨prs, hp1, hp2, hp3, hp4⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, hp1, hp2, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hp3 at_ row hslot
          · exact hp3 j rj hsj
        · intro n rep0; rw [hp4 n rep0]; constructor
          · rintro ⟨j, rj, hsj, hid, hmem⟩
            by_cases hja : j = at_
            · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              exact ⟨at_, row2, (hslot_cases at_ row2).mpr (Or.inl ⟨rfl, rfl⟩), hid, hmem⟩
            · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hmem⟩
          · rintro ⟨j, rj, hsj, hid, hmem⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨at_, row, hslot, hid, hmem⟩
            · exact ⟨j, rj, hsj, hid, hmem⟩ }
  have hlistenClean : ∀ n ∈ names (toHostLog (l ++ es)),
      Uniq.AllListenStartClean (cs' n) := by
    intro n named c0 member next
    have oldNamed := (hnames_iff n).mp named
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hrows.listen_start_clean nm oldNamed c0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · simp [nextStart, hinc'_proto] at next
    · simp only [cs', same, ↓reduceIte] at member
      exact hrows.listen_start_clean n oldNamed c0 member next
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ es)) :=
    hthl.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows.handOffs_complete ordinary
  have recipient : ∀ j r c, ActiveRowInc mem laws s' cs' (l ++ es) j r c →
      r.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ es)) cs' (slotRecordId j r) c = true := by
    intro j r c active reopen
    obtain ⟨different, old⟩ := hact_other j r c active
    have same : cs' (slotRecordId j r) = cs (slotRecordId j r) := by
      simp [cs', hslot_ne_nm j r different old.1]
    rw [hthl, hostHandedOff_append_same same
      (fun i donor close t _ got closes _ =>
        TcpLayerTopFrameToListen.handOffRecipient_in_prefix hrows.handOffs_complete ordinary i donor close t got closes)
      (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n))
      (fun i _ n _ => congrArg (·.listening)
        (TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take i)) (currentFrame i n)))
      c (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
    exact hrows.handoff_recipient j r c old reopen
  have floor : HandoffIsnFloor mem laws s' cs' (l ++ es) := by
    apply TcpLayerTopRecoverable.handoffIsnFloor_append hrows.handoff_isn_floor
      hrows.handOffs_complete hthl ordinary currentFrame
    intro j r c active k _ chosen
    obtain ⟨different, old⟩ := hact_other j r c active
    rw [show cs' (slotRecordId j r) = cs (slotRecordId j r) by
      simp [cs', hslot_ne_nm j r different old.1]] at chosen
    exact ⟨j, r, c, old, rfl, rfl, id, chosen⟩
  have hRows' : RowsInv mem laws config key cookieKey s' cs' (l ++ es) :=
    (hrows.keep (gen := hs'_gen) (complete := complete) (recipient := recipient) (floor := floor) (fun j g hmem => by
        rw [hnames_iff] at hmem
        exact hmem)
    { count_ok := by obtain ⟨n, hn, hle⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans hn, hle⟩
      listen_start_clean := hlistenClean
      rows := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact
            { (hrows.rows at_ row hslot) with
              cold_mask_sound := by
                  obtain ⟨htx, hrx⟩ := hrows.cold_mask_sound at_ row hslot
                  constructor
                  · intro h1
                    rw [show row2.cold_mask = row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) from rfl, hcm_bits.2.1]
                    apply htx
                    simp only [coldTx, row2, synSentAbortedRow, Bool.or_eq_true] at h1 ⊢
                    rcases h1 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
                    · simp at h
                    · simp at h
                    · exact Or.inr h
                  · intro h2
                    rw [show row2.cold_mask = row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) from rfl, hcm_bits.2.2]
                    apply hrx
                    simp only [coldRx, row2, synSentAbortedRow, Bool.or_eq_true] at h2 ⊢
                    rcases h2 with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
                    · exfalso; exact absurd h (by simp [hftwf])
                    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
                    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
                    · exact Or.inl (Or.inl (Or.inr h))
                    · exact Or.inl (Or.inr h)
                    · exact Or.inr h
              live_no_reset := fun hne => by
                  exact absurd rfl hne
              live_no_close_report := fun hne => by
                  exact absurd rfl hne
              est_fin_none := by
                  intro established; cases established
              est_recv_fin := by
                  intro established; cases established
              syn_una_iss_sync := fun hft0 => by
                  exact False.elim hft0
              ts_offset_sync := fun hft0 => by
                  exact False.elim hft0
              receive_shift_sync := fun hft0 => by
                  exact False.elim hft0
              pre_sync_clean := by
                  refine ⟨fun _ => hf_i.window_limit, (fun h => by cases h), (fun h => by cases h)⟩
              send_max_le_buf := fun hft0 => by
                  exact False.elim hft0 }
        · exact hrows.rows j rj hsj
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
          · have hcs_eq : crossingSyns inc'.proto = crossingSyns inc.proto := by
              rw [hinc'_proto]; exact crossingSyns_snoc_closed inc.proto t .abort
            have hos_eq : ourSyns inc'.proto = ourSyns inc.proto := by
              rw [hinc'_proto]; exact ourSyns_snoc_closed inc.proto t .abort
            have hps_eq : peerSyns inc'.proto = peerSyns inc.proto := by
              rw [hinc'_proto]; exact peerSyns_snoc_closed inc.proto t .abort
            rw [hcs_eq] at hnc; rw [hos_eq, hps_eq]
            exact hrows.all_syns_ws nm hn inc hinc_mem hnc
        · simp only [cs', hnn, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
        · refine { hwf_i with
            recv_ring := ?_
            send_ring := ?_
            early_runs := ?_
            closed := ?_
            listener := (fun h => by cases h)
            connected := (fun h => False.elim h)
            flight := FlightSlotWf.of_cleared (runsLaw laws) row.flight _ _ _ _ }
          · -- RingWf row2.recv.buffer (start = 0, len = 0)
            exact ⟨hwf_i.recv_ring.1, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩
          · -- RingWf row2.send.buffer (start = 0, len = 0)
            exact ⟨hwf_i.send_ring.1, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩
          · -- RunsInv row2.recv.early (len = 0)
            refine ⟨Nat.zero_le _, by simp [TcpLayerSackInv.boardOf, SackRecovery.Apart, row2, synSentAbortedRow],
              by simp [TcpLayerSackInv.boardOf, row2, synSentAbortedRow]⟩
          · -- row2.state = .Closed
            intro _
            refine ⟨by simp [row2, synSentAbortedRow, hrst_none], by simp [row2, synSentAbortedRow, conn.Timers.NONE_eq], hcm_bits.1⟩
        · have hwf := hrows.slot_wf j rj hsj
          have hne_id := hslot_ne_nm j rj hja hsj
          refine { hwf with
              listener := ?_
              connected := ?_ }
          · intro hl; obtain ⟨hw, c0, hgl, hm, hgp⟩ := hwf.listener hl
            exact ⟨hw, c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
          · intro hft0
            obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, c0, hgl, hm, hgp⟩ :=
              hwf.connected hft0
            exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
              f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              c0, by simp [cs', hne_id, hgl], hrm_other _ _ _ hne_id hm, hgp⟩
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        rw [hnames_iff] at hn
        have hht' : ∀ e0 ∈ toHostLog (l ++ es), ∀ ta, e0.time = some ta → ta ≤ t := fun e0 he0 ta hta => by
          have := hClk'.host_time_le e0 he0 ta hta; rwa [hf_clk, ← ht_eq_eff] at this
        have hCl' : Uniq.AllReopenClean (cs' n) := fun c1 hc1 y m hcar => by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc1
            rcases hc1 with hi | rfl
            · exact hrows.reopen_no_syn_data nm hn c1 (by rw [hcs_nm]; exact List.mem_append_left _ hi) y m hcar
            · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
          · simp only [cs', hnn, ↓reduceIte] at hc1; exact hrows.reopen_no_syn_data n hn c1 hc1 y m hcar
        by_cases hself : n = nm ∧ c0 = inc'
        · obtain ⟨rfl, rfl⟩ := hself
          have hend_inc' : ended inc'.proto = true := by
            rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact hend'
          refine ⟨hend_inc', ⟨net, hnet,
              by rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact howed',
              by rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact hpab',
              fun _ => hend_inc', by rw [hinc'_ent]; exact (by exact_flag hno'),
              fun _ => Or.inr hend_inc', fun _ => hend_inc',
              by rw [hinc'_ent]; exact hret', by rw [hinc'_ent]; exact hact'⟩, fun hrec' => ?_⟩
          rw [hlat_eq] at hrec'
          have hws' : Uniq.SynsWsConsistent inc'.proto := fun hnc => by
            have hcs_eq : crossingSyns inc'.proto = crossingSyns inc.proto := by
              rw [hinc'_proto]; exact crossingSyns_snoc_closed inc.proto t .abort
            have hos_eq : ourSyns inc'.proto = ourSyns inc.proto := by
              rw [hinc'_proto]; exact ourSyns_snoc_closed inc.proto t .abort
            have hps_eq : peerSyns inc'.proto = peerSyns inc.proto := by
              rw [hinc'_proto]; exact peerSyns_snoc_closed inc.proto t .abort
            rw [hcs_eq] at hnc; rw [hos_eq, hps_eq]
            exact hrows.all_syns_ws nm hn inc hinc_mem hnc
          have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff nm).mpr hn) hCl'
            (hlistenClean nm ((hnames_iff nm).mpr hn)) hc0 hws'
          have hval' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc'.agreed inc'.proto := by
            rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact htrace'.2.2.2.2.1
          exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls hval' hend_inc' hack'⟩
        · have hc0_old : c0 ∈ cs n := by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · rw [hcs_nm]; exact List.mem_append_left _ hi
              · exact False.elim (hself ⟨rfl, rfl⟩)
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
              · exact hself ⟨rfl, rfl⟩
            · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_j, hid,
                hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hja hsj) hm_j⟩
          obtain ⟨hend, hrest, _⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
          refine ⟨hend, hrest, fun hrec' => ?_⟩
          rw [hlat_eq] at hrec'
          have hack' := Uniq.ackDeadlinesOkCalls_of_recoverable hreads' hht' hrec' ((hnames_iff n).mpr hn) hCl'
            (hlistenClean n ((hnames_iff n).mpr hn)) hc0
            (hrows.all_syns_ws n hn c0 hc0_old)
          obtain ⟨net0, _, _, htr0⟩ := (hreads'.1 n ((hnames_iff n).mpr hn)).incOk c0 hc0
          exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · exact False.elim hft1
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact False.elim hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      reopen_saved_sync := fun j rj c0 ha hftw => by
        obtain ⟨hja, ha0⟩ := hact_other j rj c0 ha
        exact hrows.reopen_saved_sync j rj c0 ha0 hftw })
  have hNb' : NotBeforeInv mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => hnb.rto_floor j rj c0 (hact_other j rj c0 ha).2 hne
      persist_at_una := fun j rj c0 ha =>
        (hnb.persist_at_una j rj c0 (hact_other j rj c0 ha).2).clock_mono
          (by rw [hf_clk]; exact hclk_le)
      persist_floor := fun j rj c0 ha hne => hnb.persist_floor j rj c0 (hact_other j rj c0 ha).2 hne
      time_wait_exact := fun j rj c0 ha htw => hnb.time_wait_exact j rj c0 (hact_other j rj c0 ha).2 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact ⟨by simp [row2, synSentAbortedRow, conn.Timers.NONE_eq], rfl⟩
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd rfl hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact absurd (by simp [row2, synSentAbortedRow, conn.Timers.NONE_eq]) hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · refine ⟨by simp [row2, synSentAbortedRow, conn.Timers.NONE_eq], fun _ => rfl,
            fun _ => ⟨rfl, rfl, rfl⟩,
            fun _ => ⟨by simp [row2, synSentAbortedRow, keepAliveDeadline],
              by simp [row2, synSentAbortedRow, userTimeoutDeadline]⟩,
            KaOwedDue.of_no rfl⟩
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · simp [row2, synSentAbortedRow, conn.Timers.NONE_eq]
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne =>
        owedHeld_mono (hdue.owed_conn_replies j rj c0 (hact_other j rj c0 ha).2 hne)
          (by rw [hf_clk]; exact hclk_le)
      fin_queued_ready := fun j rj c0 ha h1 h2 h3 hfree =>
        hdue.fin_queued_ready j rj c0 (hact_other j rj c0 ha).2 h1 h2 h3 hfree
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        exact (hdue.active_open_syn_due j rj c0 (hact_other j rj c0 ha).2 hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by omega)⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx (hact_other j rj c0 ha).2 hidx hna hno
        refine ⟨a1, a2, a3, ?_⟩
        rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
        · exact Or.inl d1
        · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
        · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 (hact_other j rj c0 ha).2 heo
        exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        exact (hdue.unacked_retransmit_armed j rj c0 (hact_other j rj c0 ha).2 hlt).imp id
          (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b (hact_other j rj c0 ha).2 hpw hlen
        exact ⟨fun hu => (h1 hu).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
               fun hu => (h2 hu).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hdue.fin_queued_progress j rj c0 (hact_other j rj c0 ha).2 hq with d1 | d2 | d3 | d4
        · exact Or.inl d1
        · exact Or.inr (Or.inl d2)
        · exact Or.inr (Or.inr (Or.inl d3))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hdue.unsent_progress j rj c0 (hact_other j rj c0 ha).2 hft0 hns hlen huna with d1 | d2 | d3
        · exact Or.inl d1
        · exact Or.inr (Or.inl d2)
        · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · rw [show row2.reset = row.reset from rfl, hrst_none] at hnr; exact absurd rfl hnr
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 (hact_other j rj c0 ha).2 hnp
        refine ⟨hp1, ?_⟩
        rw [hf_ro]; cases row.reports.pending <;> simp [hp2] }
  have hRel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hRel.no_wire_close.append
          ((NoWireClose.conn (by intro _ equal; cases equal)).append
            (NoWireClose.conn (by intro _ equal; cases equal)))
      no_rtt_cleared := by
        rw [hthl]
        exact hRel.no_rtt_cleared.append
          ((NoRttClearLog.conn (by intro _ equal; cases equal)).append
            (NoRttClearLog.conn (by intro _ equal; cases equal)))
      open_first := by
        rw [hthl]
        exact hRel.open_first.append
          ((NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)).append
            (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, ev2, x1, x2,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    -- Every `needsAck` arrival in `inc.proto` is ALREADY acked (by `DueInv.ack_deadline_armed`, since `row.state = .SynSent`)!
    have hinc'_ack_fin : AckDeadlinesOkCalls (l ++ es) nm inc'.agreed inc'.proto ∧
        FinishedAckOkCalls (l ++ es) nm inc'.agreed inc'.proto := by
      have hact_self : ActiveRowInc mem laws s cs l at_ row inc := ⟨hslot, hne_cl, hinc_last, hrm⟩
      have hno_unacked : ∀ idx rx, inc.proto[idx]? = some (.received rx) →
          needsAck inc.agreed (inc.proto.take idx) rx = true →
          ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
            acksRx inc.agreed (inc.proto.take idx) rx tx = true := by
        intro idx rx hi hna
        by_contra hno
        have hno' : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
            acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
          intro k tx hik hk
          cases ha : acksRx inc.agreed (inc.proto.take idx) rx tx with
          | false => rfl
          | true => exact False.elim (hno ⟨k, tx, hik, hk, ha⟩)
        exact absurd hst (hdue.ack_deadline_armed at_ row inc idx rx hact_self hi hna hno').2.2.1
      have hval' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc'.agreed inc'.proto := by
        rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact htrace'.2.2.2.2.1
      have hack_inc' : AckDeadlinesOkCalls (l ++ es) nm inc'.agreed inc'.proto := by
        rw [hinc'_proto]
        intro idx j rx hij hi hna ⟨e0, hj, hge⟩
        have hilt : idx < inc.proto.length := by
          have hl : idx < (inc.proto ++ [Event.closed t .abort]).length := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hl
          by_contra hge_i
          have heq : idx = inc.proto.length := by omega
          subst heq; simp at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hna ⊢
        by_cases hjlt : j < inc.proto.length
        · rw [List.getElem?_append_left hjlt] at hj
          rcases hack_l nm hrm.in_names inc hinc_mem idx j rx hij hi hna ⟨e0, hj, hge⟩ with
            ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ | hdef
          · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hk, hkt, hacks⟩
          · exact Or.inr (ackDeferredBelow_append_right hdef)
        · have hjlen : j < inc.proto.length + 1 := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
          have hjeq : j = inc.proto.length := by omega
          subst hjeq; simp at hj; subst hj
          rcases hlive_l at_ row inc hact_self idx rx hi hna with
            ⟨k, tx, hik, hk, htm, hacks⟩ | hlt_t | hdef
          · have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            rcases htm with hkt | hdef
            · exact Or.inl ⟨k, tx, hik, hklt, by rw [List.getElem?_append_left hklt]; exact hk, hkt, hacks⟩
            · exact Or.inr (ackDeferredBelow_append_right hdef)
          · simp [Event.time] at hge; omega
          · exact Or.inr (ackDeferredBelow_append_right hdef)
      exact ⟨hack_inc', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls hval'
        (by rw [show inc'.proto = proj (entries inc'.log) from rfl, hinc'_ent]; exact hend') hack_inc'⟩
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (t := t)
      (by rw [hf_clk, ht_eq_eff]) ?_ ?_ ?_ noUnmatched
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · exact hinc'_ack_fin.1
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      by_cases hself : n = nm ∧ c0 = inc'
      · obtain ⟨rfl, rfl⟩ := hself; exact hinc'_ack_fin.2
      · have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hi | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hi
            · exact False.elim (hself ⟨rfl, rfl⟩)
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hna_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
        exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      obtain ⟨_, ha0⟩ := hact_other j rj c0 ha
      rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
      · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  exact ⟨.Done, s', harr, trivial, Or.inl ⟨es, hRel', hAt, hOT, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

#print axioms arrive_icmp_abort_syn_sent

end TcpLayerTopHandshakeArriveIcmpEnd
