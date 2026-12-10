import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Proto
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.Handshake.Icmp.Trace.EndpointTraceUntimedSnocIcmpClosedAbort
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeArriveIcmp: case 2b: a matched TooBig lowering congestion.mss on an established row -/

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
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp

variable {cookieKey : Option TcpCookieKey}
open TcpLayerScoreboard (ok_inj)

/-! ## Case 2b: Matched `TooBig` `path_mtu` lowering `congestion.mss` on an established row -/

variable {M Bf Rn Rw Ow : Type}

theorem arrive_icmp_path_mtu_cong [noCookie : NoCookieKey cookieKey] {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (pmss smss cmss : U64) (ow : Bool)
    (v6 : Bool) (msg : fictionet_interface_datagrams.IcmpMessage)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_ss : row.state ≠ .SynSent) (hnot_sr : row.state ≠ .SynReceived)
    (huna_ne_iss : row.send.una ≠ row.send.iss)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    (htb : (v6 = true ∧ msg.kind.val = 2) ∨ (v6 = false ∧ msg.kind.val = 3 ∧ msg.code.val = 4))
    (hsm : smss.val ≤ row.agreed.send_mss.val)
    (hcm : cmss.val ≤ row.congestion.mss.val)
    (hsm_cm : row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val)
    (how : row.owes = true → ow = true)
    (_hrec_or_dup : row.congestion.recovery = .Fast ∨ row.congestion.duplicate_acks.val < 3)
    (hpath : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      ∀ net, network inc.pair = some net →
      (tcpErroredOf e).pathMtuFeedback inc.agreed inc.proto
          (pathLimit ((tcpLocalConfigOf config.receive_bytes key).pathVersion
            (if (tcpErroredOf e).ipv6 then .v6 else .v4)) inc.proto) = none ∧
        cmss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log))
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        if j = at_ then ok (some
          { row with
            owes := ow,
            incarnation.agreed := { row.agreed with send_mss := smss },
            incarnation.congestion := { row.congestion with mss := cmss },
            incarnation.send_cold := { row.send_cold with path_mss := pmss } })
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Error p e)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  let row' : conn.Conn Bf Rn :=
    { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes key (tcpCookieTags none)
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right (callTime now) (r.latest l)
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.connected hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ :=
    (hrows.connected hslot hft).matched
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  have hest_inc : established inc.agreed inc.proto = true := by
    have hiss_lt_una : row.send.iss.val < row.send.una.val := by
      have h1 := hf_i.iss_le_una
      have hne : row.send.una.val ≠ row.send.iss.val := fun hv => huna_ne_iss (UScalar.eq_of_val_eq hv)
      omega
    have hiss_lt_max : row.send.iss.val < row.send.max.val := by
      have h2 := hf_i.una_le_next; have h3 := hf_i.next_le_max; omega
    have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      have h0 := (hrm.snd_sync hft hiss_lt_max).2.2.2.1
      simpa [hiss_lt_una] using h0
    have hph := hrm.phase_eq
    have hst_est : rowPhase row = .synchronized := by
      cases hst : row.state <;> rw [hst] at hft hnot_ss hnot_sr
      · exact False.elim hft
      · exact False.elim hft
      · exact absurd rfl hnot_ss
      · exact absurd rfl hnot_sr
      all_goals (unfold rowPhase; rw [hst])
    rw [hst_est] at hph
    unfold phase at hph
    split at hph
    · rename_i hor
      rcases (Bool.or_eq_true _ _).mp hor with hest | hpf
      · exact hest
      · have hps : (peerSyn inc.proto).isSome = true := ((Bool.and_eq_true _ _).mp hpf).1
        unfold established; rw [hps, hsa_t]; rfl
    · split at hph
      · cases hph
      · split at hph <;> cases hph
  obtain ⟨⟨pc, hpc_now, hpc_cwnd, hpc_ssth, hpc_smss⟩, hsm_le_cm, _⟩ := hrm.cong_sync hft hest_inc
  let cv : CongestionVars := { pc with smss := cmss.val }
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
  let x2 : Tagged Msg := ⟨none, none, .entry (.congestion t cv)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let ev2 : CallsEv Msg := .host (.conn nm x2)
  let es : List (CallsEv Msg) := [ev1, ev2]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1, .conn nm x2] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie, .congestion t cv] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie), .entry (.congestion t cv)])) = _
    rw [← List.append_assoc, entries_append2_icmp_cong]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_append2_icmp_cong]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hnq_ie : ie.sourceQuench = false := by
    unfold IcmpError.sourceQuench
    rw [← hv6_eq, ← hkind_eq]
    rcases htb with ⟨hv6, hk⟩ | ⟨hv6, hk, _⟩ <;> simp [hv6, hk]
  have hns_ie : ie.soft = false := by
    unfold IcmpError.soft
    rw [← hv6_eq, ← hkind_eq, ← hcode_eq]
    rcases htb with ⟨hv6, hk⟩ | ⟨hv6, hk, hc⟩
    · simp [hv6, hk]
    · simp [hv6, hk, hc]
  obtain ⟨hfeedback, hcap⟩ := hpath inc hrm net hnet
  have hsmss_le : cmss.val ≤ pc.smss := by
    have : cmss.val ≤ row.congestion.mss.val := hcm
    omega
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .congestion t cv]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    apply icmpPathMtuOk_append_icmp oldPmtu t ie [.congestion t cv]
    · intro i ti err; cases i <;> simp
    · dsimp only
      rw [show proj (entries inc.log) = inc.proto from rfl, hfeedback]
      intro t' limit h; cases h
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_congestion
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie pc cmss.val
    htrace hrm.no_pending_obl hent_le hpc_now hnq_ie hns_ie
    (by rw [smssCap_snoc_icmp]; exact hcap) hsmss_le pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, hnet, fun z hz => ?_, by
      rw [hinc'_ent]
      exact htrace'.cookie_eq (TcpLayerCookie.any_isRebuilt_append (by
        intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl)).symm⟩
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
    rcases hz with h0 | rfl | rfl
    · exact hev_ok z h0
    · trivial
    · trivial
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    exact incReopens_append2_same_proto init inc x1.ev x2.ev hinc'_proto h0
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rw [← hpair_eq]; exact hqpair, ?_, fun _ hq => Option.some.inj hq.symm⟩
    unfold Holds; rw [hrec_tcb]
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl; simpa [totalOwn] using hfl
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
  have hstate_same : ∀ d, (d = 1 ∨ d = 2) →
      stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + d) (awaitsAt nm (toHostLog l)) =
        recordAt cs (toHostLog l) nm := by
    intro d hd
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub_d : (subLog nm (toHostLog l)).length + d - totalOwn init = inc.own.length + d := by omega
    simp only [current, hsub, hsub_d, inc', List.take_length]
    rcases hd with rfl | rfl
    · have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
        rw [List.take_append]; simp
      rw [htk]
      have hp1 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = proj (entries (inc.carried ++ inc.own)) := by
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, proj, x1, Entry.event?]
      have hl1 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
        unfold HostForm.listens
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, lastCall]
      have ha1 : activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = activeOpen (inc.carried ++ inc.own) := by
        unfold activeOpen
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, lastCall]
      simp [hp1, hl1, ha1]
    · have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 2) = inc.own ++ [x1.ev, x2.ev] :=
        List.take_of_length_le (by simp)
      rw [htk]
      have hl2 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
        rw [← List.append_assoc]; exact listens_append2_icmp_cong _ t ie cv
      have ha2 : activeOpen (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = activeOpen (inc.carried ++ inc.own) := by
        unfold activeOpen
        rw [← List.append_assoc, entries_append2_icmp_cong, lastCall_append2_icmp_cong]
      have hp2 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev, x2.ev]))) = proj (entries (inc.carried ++ inc.own)) := hinc'_proto
      simp [hp2, hl2, ha2]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags none) := by
    rw [hthl]
    exact hostReads_append2_existing_conn hreads nm x1 x2 init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto, hrm.not_ended] at hend; cases hend)
      hreop'
      (by unfold TagOk Fits; refine ⟨fun _ hq => Option.some.inj hq.symm, fun _ => rfl,
            fun _ _ _ h => by simp [x1, Ev.ends] at h, by simp [x1, OpensOk, Ev.openCall]⟩)
      (by unfold TagOk Fits; refine ⟨fun _ h => by simp [x2] at h, fun h => by simp [x2, Ev.addressed] at h,
            fun _ _ _ h => by simp [x2, Ev.ends] at h, by simp [x2, OpensOk, Ev.openCall]⟩)
      hrows.handOffs_complete (by intro u; simp [x1]) (by intro u; simp [x2])
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by change (sndState inc'.agreed inc'.proto).iss = _; rw [hinc'_proto]))
      contextual hev1 (fun _ _ => trivial) rfl rfl
      (fun a ha ta tb hta htb => by
        simp only [x1, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun a ha ta tb hta htb => by
        simp only [x2, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb; exact hht_le a ha ta hta)
      (fun t1 t2 ht1 ht2 => by
        simp only [x1, x2, Ev.time, Entry.time, Option.some.injEq] at ht1 ht2; omega)
      (fun nm' p' hne hp => by
        rw [hstate_same 1 (Or.inl rfl)] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
      (fun nm' p' hne hp => by
        rw [hstate_same 2 (Or.inr rfl)] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_append2 hRel.clock_inv.non_decreasing rfl rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [es, ev1, ev2]),
      hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, x2, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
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
  have hnames_eq : names (toHostLog (l ++ es)) = names (toHostLog l) ++ [nm, nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hnames_eq, List.mem_append, List.mem_cons, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun h1 => h1.elim (· ▸ hrm.in_names) (· ▸ hrm.in_names)), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    have hsp : toHostLog l ++ [HostEv.conn nm x1, HostEv.conn nm x2] =
        (toHostLog l ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
    rw [hthl, hsp]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x2 rfl, awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrep_owed_imp : s'.reports_owed = false → s.reports_owed = false := fun hf => by
    rcases hf_ro with ht | heq
    · rw [ht] at hf; cases hf
    · rwa [← heq]
  have hrep_owed_true : s.reports_owed = true → s'.reports_owed = true := fun ht => by
    rcases hf_ro with h | heq
    · exact h
    · rw [heq]; exact ht
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' := by
    refine TcpLayerTopFrame.rowMatchesInc_frame hrm
      (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) [.agreed, .congestion]
      (fun p hp => by
        cases p <;> first
          | exact absurd (by decide) hp
          | repeat' constructor)
      (.pfx :: TcpLayerTopFrame.protoKept) (fun o ho => by
        rcases List.mem_cons.mp ho with rfl | ho
        · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
          exact ⟨_, TcpLayerTopFrame.appendOwn_entries _ _⟩
        · exact TcpLayerTopFrame.protoKept_kept rfl o ho) ?_
    frame_rest
    case in_names =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .in_names
      exact (hnames_iff nm).mpr hrm.in_names
    case not_ended =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .not_ended
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_proto]; exact hrm.not_ended
    case not_awaiting_rst =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .not_awaiting_rst
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_proto]; exact hrm.not_awaiting_rst
    case not_pending_abort =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .not_pending_abort
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_proto]; exact hrm.not_pending_abort
    case no_abort_call =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .no_abort_call
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_ent, any_abortCall_append2_icmp_cong]; exact hrm.no_abort_call
    case no_pending_obl =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .no_pending_obl
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_ent]; exact (TcpProtoSpec.NoPendingEndpointObligations.withCookie hno' _)
    case listening_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .listening_eq
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_ent, listening_append2_icmp_cong]; exact hrm.listening_eq
    case passive_binding_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .passive_binding_sync
      have hl : HostForm.listens inc'.log = HostForm.listens inc.log := by
        show HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = _
        rw [← List.append_assoc]; exact listens_append2_icmp_cong _ t ie cv
      dsimp only [TcpLayerTopFrame.Fld.holds]
      rw [haw_eq, hl]
      exact hrm.passive_binding_sync
    case release_orphaned =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .release_orphaned
      dsimp only [TcpLayerTopFrame.Fld.holds]
      rw [TcpLayerLogReleased.releasedIn_of_entries_noUser hinc'_ent
        (by intro e he t c h; subst h; simp at he)]
      exact hrm.release_orphaned
    case listen_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .listen_sync
      exact fun hlis => by rw [hlis] at hft; exact False.elim hft
    case syn_sent_syns =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .syn_sent_syns
      exact fun hss => absurd hss hnot_ss
    case syn_recv_listen_carried =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .syn_recv_listen_carried
      exact fun hsr => absurd hsr hnot_sr
    case agreed_scaling_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .agreed_scaling_sync
      exact fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync hft0 hns
    case agreed_sack_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .agreed_sack_sync
      exact fun hft0 hns htw => by rw [hinc'_proto]; exact hrm.agreed_sack_sync hft0 hns htw
    case repair_sack_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .repair_sack_sync
      exact hrm.repair_sack_sync
    case live_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .live_sync
      exact fun hft0 => by
        obtain ⟨a1, a2⟩ := hrm.live_sync hft0
        exact ⟨by rw [hinc'_ent, connectionLive_append2_icmp_cong]; exact a1,
               fun hss => absurd hss hnot_ss⟩
    case fin_called_iff =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .fin_called_iff
      exact fun hft0 => by rw [hinc'_ent, any_closeCall_append2_icmp_cong]; exact hrm.fin_called_iff hft0
    case rx_urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .rx_urgent_sync
      exact fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_cong]; exact hrm.rx_urgent_sync hft0 hns hnf
    case agreed_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .agreed_sync
      exact fun hft0 hns => by
        rw [hinc'_proto]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm.agreed_sync hft0 hns
        exact ⟨Nat.le_trans hsm a1, a2, a3, a4, a5, a6⟩
    case ts_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .ts_sync
      exact fun hft0 hon => by rw [hinc'_proto]; exact hrm.ts_sync hft0 hon
    case settings_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .settings_sync
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc'_ent]
      have hlc : ∀ {α : Type} (p : UserCall → Option α),
          lastCall (entries inc.log ++ [.icmp t ie, .congestion t cv]) p = lastCall (entries inc.log) p :=
        fun p => lastCall_append2_icmp_cong (entries inc.log) t ie cv p
      simpa [TcpLayerTopFrame.Fld.holds, row', nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow,
        reportsOn, diffservNow, ttlNow, openedPassively, hlc]
        using (TcpLayerTopFrame.rowMatchesInc_field hrm .settings_sync)
    case cong_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .cong_sync
      exact fun hft0 hest => by
        rw [hinc'_proto] at hest
        have previous := hrm.cong_sync hft0 hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
        have hcong_tk1 : congestionNow ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take
            ((entries inc.log).length + 1)) = some pc := by
          have htk : (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take
              ((entries inc.log).length + 1) = entries inc.log ++ [.icmp t ie] := by
            rw [List.take_append]; simp
          rw [htk]; unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; exact hpc_now
        have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie, .congestion t cv]
          c14 hinc'_ent rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
          (fun j x m hj => by
            match j with
            | 0 => simp at hj
            | 1 => simp at hj
            | _ + 2 => simp at hj)
          (fun j t' cv' pc' hj hpc' => by
            match j with
            | 0 => simp at hj
            | 1 =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Entry.congestion.injEq] at hj
              obtain ⟨-, rfl⟩ := hj
              rw [hcong_tk1] at hpc'
              cases hpc'
              exact Nat.le_refl _
            | _ + 2 => simp at hj)
        refine ⟨⟨cv, by rw [hinc'_ent, congestionNow_append2_icmp_cong], hpc_cwnd, hpc_ssth, rfl⟩,
          hsm_cm c2, Nat.le_trans hcm c3,
          by rw [hinc'_ent, dupAcks_append2_icmp_cong]; exact c4,
          by rw [hinc'_ent, dupAcks_append2_icmp_cong]; exact c5,
          by rw [hinc'_ent, inRecovery_append2_icmp_cong, lossEpisode_append2_icmp_cong]; exact c6,
          by rw [hinc'_ent, inRecovery_append2_icmp_cong, lossEpisode_append2_icmp_cong]; exact c7,
          fun ep hep => by
            rw [hinc'_ent, lossEpisode_append2_icmp_cong] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hinc'_ent]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie, Entry.congestion t cv])
              (fun e he s n h => by subst h; simp at he)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
          by rw [hinc'_ent, rtoRecoveryPoint_append2_icmp_cong]; exact c9,
          by rw [hinc'_proto]; exact c10,
          by rw [hinc'_proto]; exact c11,
          by rw [hinc'_ent, lossEpisode_append2_icmp_cong]; exact c12,
          fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc hstay => ?_, hrep⟩
        rw [hinc'_ent] at hi0 hget hss hstay ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
        rw [getElem?_append2_lt hi0_lt] at hget
        rw [take_append2_le _ _ _ (by omega)] at hss
        have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
        have hcong_tk : congestionNow ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take ((entries inc.log).length + 1)) = some pc := by
          have htk : (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take ((entries inc.log).length + 1) =
              entries inc.log ++ [.icmp t ie] := by rw [List.take_append]; simp
          rw [htk]; unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; exact hpc_now
        have hsum_eq :
            (((List.range (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).length).filter
                (fun k => i0 < k ∧ k ≤ (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).length - 1)).map
              fun k => match (entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv])[k]?,
                  congestionNow ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take k) with
                | some (.congestion _ c), some pc0 =>
                  if cubicOn ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take k) = false ∧
                     pc0.ssthresh ≤ pc0.cwnd ∧
                     caGrowth inc.agreed ((entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv]).take k) = true
                  then c.cwnd - pc0.cwnd else 0
                | _, _ => 0).sum =
            (((List.range (entries inc.log).length).filter (fun k => i0 < k ∧ k ≤ (entries inc.log).length - 1)).map
              fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
                | some (.congestion _ c), some pc0 =>
                  if cubicOn ((entries inc.log).take k) = false ∧ pc0.ssthresh ≤ pc0.cwnd ∧
                     caGrowth inc.agreed ((entries inc.log).take k) = true
                  then c.cwnd - pc0.cwnd else 0
                | _, _ => 0).sum := by
          apply sum_range_append2 (entries inc.log) (.icmp t ie) (.congestion t cv) i0 hi0_lt
          · simp [getElem?_append2_eq1]
          · simp [getElem?_append2_eq2, hcong_tk, cv]
          · intro k hk; rw [getElem?_append2_lt hk, take_append2_le _ _ _ (by omega)]
        dsimp only [inc', row'] at hres ⊢
        refine ⟨fun h => hsum_eq.trans (hres.1 h), fun h => ?_⟩
        exact Nat.le_trans (Nat.le_of_eq hsum_eq)
          (Nat.le_trans (hres.2 h) (maxSmss_append2_icmp_cong_ge (entries inc.log) t ie cv i0 hi0_lt))
    case cubic_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .cubic_sync
      exact fun four notTimeWait active => by
        rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent]
        rw [show entries inc.log ++ [Entry.icmp t ie, Entry.congestion t cv] =
          (entries inc.log ++ [Entry.icmp t ie]) ++ [Entry.congestion t cv] from
          (List.append_assoc (entries inc.log) [Entry.icmp t ie] [Entry.congestion t cv]).symm]
        have bound : cubicCaBounds inc.agreed
            ((entries inc.log ++ [Entry.icmp t ie]) ++ [Entry.congestion t cv]) =
            cubicCaBounds inc.agreed (entries inc.log ++ [Entry.icmp t ie]) := by
          unfold cubicCaBounds
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
            congestionNow_snoc_icmp, hpc_now]
          simp [cv]
        rw [bound]
        rw [cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        exact hrm.cubic_sync four notTimeWait active
    case ecn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .ecn_sync
      exact fun hft0 => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft0
        refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
          by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
          by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
          by rw [hinc'_ent, reducedThisWindow_append2_icmp_cong _ _ _ _ _ _ hpc_now]; exact e7,
          fun hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt => ?_,
          by
            rw [hinc'_ent, hinc'_proto, TcpLayerTopInv.MarkerCovers,
              lastReductionOffset_append2_icmp_cong _ _ _ _ _ _ hpc_now,
              sentNew_append2_icmp_cong]
            exact e10⟩
        rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_append2_ne hi0 (by intro h0; cases h0) (by intro h0; cases h0)
        rw [getElem?_append2_lt hi0_lt] at hi0
        rw [take_append2_le _ _ _ (by omega)] at hmay hnr hc0
        rw [rtoAtReaction_append2_icmp _ _ _ _ _ _ i0 hi0_lt]
        exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
          (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_append2_lt hj]))
    case receive_mss_ok =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .receive_mss_ok
      exact hrm.receive_mss_ok
    case ecn_setup_syn_ack =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .ecn_setup_syn_ack
      exact fun hft0 hecn huna => by rw [hinc'_proto]; exact hrm.ecn_setup_syn_ack hft0 hecn huna
    case urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .urgent_sync
      exact fun hft0 => by
        rw [hinc'_proto, hinc'_ent, urgentEndOffset_append2_icmp_cong]; exact hrm.urgent_sync hft0
    case ack_allowance_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .ack_allowance_sync
      exact fun hft0 hns => by
        rw [hinc'_proto]
        obtain ⟨h1, h2, h3⟩ := hrm.ack_allowance_sync hft0 hns
        refine ⟨h1, h2, fun ho => ?_⟩
        rcases h3 ho with h | h | hopen
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ?_)
          unfold OfferOpens at hopen ⊢
          exact wndOf_scaled_step_mono (min_le_min (le_refl _) hsm) hopen
    case ack_owed_read =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .ack_owed_read
      exact fun hft0 hns hao h0 hno => by
        rw [hinc'_proto] at h0 hno
        rw [hinc'_ent]
        exact readSinceAck_append (by simp [AckSend]) (hrm.ack_owed_read hft0 hns hao h0 hno)
    case settings_reads =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .settings_reads
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc'_ent]
      exact settingsReads_of_append (by simp [Entry.setting]) rfl hrm.settings_reads
    case retrans_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .retrans_sync
      exact fun hft0 hlt => by
        dsimp only [row'] at hlt
        have hiss_lt : row.send.iss.val < row.send.max.val := by
          have := hf_i.iss_le_una; have h0 : row.send.una.val < row.send.max.val := hlt; omega
        obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt
        have hout := outstanding_una_of_snd_sync hiss_eq huna_eq hnxt_eq hlt (span_of_room hf_i.send_room)
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt
        refine ⟨by rw [hinc'_ent, stalledSince_append2_icmp_cong _ _ _ _ _ _ hout]; exact r1,
          r2,
          fun hw0 => by
            rw [hinc'_ent, TcpLayerTopInv.rtoProbeSince_append2_keep _ _ _ _ _
              ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
              (probeTransmissions_append2_icmp_cong _ _ _ _ _ _ hout)]
            exact r3 hw0,
          fun hr1 hron => by
            rw [hinc'_ent] at hron ⊢
            have hron0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
              unfold reportsOn settingsNow at hron ⊢
              rwa [Settings.read_append] at hron
            obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hr1 hron0
            have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
            exact ⟨k, tk, TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_, _] _ _
              (fun _ he => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;> exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩) hss,
              by rw [take_append2_le _ _ _ (by omega)]; exact hreach,
              by rwa [getElem?_append2_lt hklt]⟩⟩
    case rto_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .rto_sync
      exact fun hft0 => by
        rw [hinc'_ent, rtoAfter_append2_icmp_cong]; exact hrm.rto_sync hft0
    case retrans_timer_ge_lastSend =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .retrans_timer_ge_lastSend
      exact fun hft0 hne hlt => by
        rw [hinc'_ent, lastSend_append2_icmp_cong]; exact hrm.retrans_timer_ge_lastSend hft0 hne hlt
    case last_send_rto =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .last_send_rto
      exact fun hft0 he y t0 r0 hout hls => by
        rw [hinc'_ent, lastSend_append2_icmp_cong] at hls
        rw [hinc'_ent, rtoAfter_append2_icmp_cong]
        rw [hinc'_proto] at he hout
        exact hrm.last_send_rto hft0 he y t0 r0 hout hls
    case karn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .karn_sync
      exact fun hft0 => by
        obtain ⟨k1, k2⟩ := hrm.karn_sync hft0
        rw [hinc'_ent]
        refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hss honce y hy1 hy2 hocc => ?_⟩
        · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
          exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_append2_lt hi0], hs_at,
            by rwa [take_append2_le _ _ _ (by omega)],
            (sentOnce_append2_icmp_cong inc.agreed (entries inc.log) t ie cv hi0 s0).mpr honce, hocc⟩
        · have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
          rw [getElem?_append2_lt hi0_lt] at hget
          rw [take_append2_le _ _ _ (by omega)] at hss
          have honce' := (sentOnce_append2_icmp_cong inc.agreed (entries inc.log) t ie cv hi0_lt s0).mp honce
          rcases k2 hoff hnf i0 s0 n0 hi0_lt hget hss honce' y hy1 hy2 hocc with
            ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
          · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_append2_lt hklt]⟩
          · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_append2_lt hklt], ?_⟩
            cases ek with
            | lossDetected _ _ | timerExpired _ => exact hm
            | sent z m => rw [take_append2_le _ _ _ (by omega)]; exact hm
            | _ => exact hm
    case written_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .written_eq
      exact fun hft0 => by rw [hinc'_ent, written_append2_icmp_cong, sentNew_append2_icmp_cong]; exact hrm.written_eq hft0
    case send_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .send_buf_bytes
      exact fun hft0 => by rw [hinc'_ent, sendStream_append2_icmp_cong]; exact hrm.send_buf_bytes hft0
    case recv_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .recv_buf_bytes
      exact fun hft0 hns => by rw [hinc'_ent, hinc'_proto, receivedStream_append2_icmp_cong]; exact hrm.recv_buf_bytes hft0 hns
    case rx_urgent_floor =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .rx_urgent_floor
      exact fun hft0 hns hnf => by
        rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_cong]; exact hrm.rx_urgent_floor hft0 hns hnf
    case crossing_offers =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .crossing_offers
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_proto]; exact hrm.crossing_offers
    case syn_unacked_syn_acks =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .syn_unacked_syn_acks
      exact fun hft0 hu0 hns0 => by rw [hinc'_proto]; exact hrm.syn_unacked_syn_acks hft0 hu0 hns0
    case syn_ack_ts_stamps =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .syn_ack_ts_stamps
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_proto]; exact hrm.syn_ack_ts_stamps
    case syn_ack_ts_offer =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .syn_ack_ts_offer
      exact syn_ack_ts_offer_of_append hrm rfl rfl rfl rfl (by rw [hinc'_proto]) (by rw [hinc'_proto]) ⟨_, hinc'_ent⟩
    case stream_closed =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ row' inc' .stream_closed
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      show StreamClosed (network inc'.pair) inc'.agreed (entries inc'.log)
      rw [hinc'_ent]
      refine hrm.stream_closed.append_ok ?_ (TcpLayerTopStreamClosed.twLive_append _ _ _ (by
        intro e he r hr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [Entry.event?] at hr))
      intro j e hj
      rcases j with _ | _ | j <;> simp at hj
      · subst hj; right; left; trivial
      · subst hj; right; right; left
        refine TcpLayerTopStreamClosed.congClosed_of_noCut (pc0 := pc) ?_ (le_refl _)
        rw [TcpLayerTopStreamClosed.take_len_add]
        simp only [List.take_succ_cons, List.take_zero]
        rw [TcpLayerTopStreamClosed.congestionNow_snoc_quiet' _ _ (by intro _ _ h; cases h)
          (by intro _ _ h; cases h)]
        exact hpc_now
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩
      passive_binding_sync := by rw [haw_eq]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun hs hp => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hm.syn_recv_listen_carried hs hp
        exact ⟨a1, a2, a3, a4, by rw [haw_eq]; exact a5, a6, a7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [haw_eq] at h'; exact h'
      syn_recv_listen_carried := fun hs hp => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hm.syn_recv_listen_carried hs hp
        exact ⟨a1, a2, a3, a4, by rw [haw_eq] at a5; exact a5, a6, a7⟩ }
  have hClk' : ClockInv mem laws config.receive_bytes key none s' (l ++ es) := by
    refine hRel.clock_inv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hf_clk]; exact hclk_le
    · clock_rest
      case clock_lt_far => rw [hf_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => rw [hf_clk, hlat_eq, ht_eq_eff]
      case host_time_le =>
        intro e0 he0 ta hta
        rw [hf_clk]
        rw [hthl, List.mem_append, List.mem_cons, List.mem_singleton] at he0
        rcases he0 with hm | rfl | rfl
        · exact Nat.le_trans (hRel.clock_inv.host_time_le e0 hm ta hta) hclk_le
        · simp only [x1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
        · simp only [x2, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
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
        · exact (hRel.clock_inv.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl hclk_le
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
      case row_fresh_isn =>
        intro j rj hsj
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_fresh_isn at_ row hslot).of_frame id rfl rfl rfl rfl rfl hclk_le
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
        obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, h1, hnd_p, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h2 at_ row hslot
          · exact h2 j rj hsj
        · intro n rep; rw [h3 n rep]; constructor
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            by_cases hja : j = at_
            · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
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
  have hlisten_clean' : ∀ n ∈ names (toHostLog (l ++ es)),
      Uniq.AllListenStartClean (cs' n) := by
    intro n hn c0 hc0 hnext
    have hn_old := (hnames_iff n).mp hn
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hi | rfl
      · exact hrows.listen_start_clean nm hn_old c0
          (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnext
      · have nextEq : nextStart inc'.toConn = nextStart inc.toConn := by
          unfold nextStart
          rw [hinc'_proto]
        have prefixEq := Uniq.startPrefix_proj_protoRel
          (a₁ := inc'.agreed) (a₂ := inc.agreed) (l₁ := inc'.log) (l₂ := inc.log)
          (Or.inl hinc'_proto)
        rw [prefixEq]
        rw [nextEq] at hnext
        exact hrows.listen_start_clean nm hn_old inc hinc_mem hnext
    · simp only [cs', hnn, ↓reduceIte] at hc0
      exact hrows.listen_start_clean n hn_old c0 hc0 hnext
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ es)) :=
    hthl.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows.handOffs_complete ordinary
  have recordFrame (i n : Nat) :
      recordAt cs' ((toHostLog l).take i) n = recordAt cs ((toHostLog l).take i) n :=
    TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take i)) (currentFrame i n)
  have priorEnded : ∀ c ∈ init, ended c.proto = true :=
    Uniq.ended_of_mem_init_linked init inc (by rw [← hcs_nm]; exact hrec_nm.2.1)
  have oldLast : inc ∉ init := fun member =>
    Bool.false_ne_true (hrm.not_ended.symm.trans (priorEnded inc member))
  have newLast : inc' ∉ init := fun member =>
    Bool.false_ne_true (hrm'.not_ended.symm.trans (priorEnded inc' member))
  have recipient : ∀ j r c, ActiveRowInc mem laws s' cs' (l ++ es) j r c →
      r.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ es)) cs' (slotRecordId j r) c = true := by
    intro j r c active reopen
    rw [hthl]
    rcases hact_cases j r c active with ⟨rfl, rfl, rfl⟩ | ⟨different, old⟩
    · change hostHandedOff _ cs' nm inc' = true
      apply TcpLayerTopRecoverable.hostHandedOff_append_extend_last
        hcs_nm (by simp [cs']) oldLast newLast rfl rfl rfl rfl currentFrame recordFrame
      exact hrows.handoff_recipient at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ reopen
    · have same : cs' (slotRecordId j r) = cs (slotRecordId j r) := by
        simp [cs', hslot_ne_nm j r different old.1]
      rw [hostHandedOff_append_same same
        (fun i donor close t _ got closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hrows.handOffs_complete ordinary i donor close t got closes)
        (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n))
        (fun i _ n _ => congrArg (·.listening) (recordFrame i n))
        c (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
      exact hrows.handoff_recipient j r c old reopen
  have floor : HandoffIsnFloor mem laws s' cs' (l ++ es) := by
    apply TcpLayerTopRecoverable.handoffIsnFloor_append hrows.handoff_isn_floor
      hrows.handOffs_complete hthl ordinary currentFrame
    intro j r c active k bound chosen
    rcases hact_cases j r c active with ⟨rfl, rfl, rfl⟩ | ⟨different, old⟩
    · change k < (subLog nm (toHostLog l)).length at bound
      have len : (subLog nm (toHostLog l)).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]; rfl
      rw [len] at bound
      change incAt (cs' nm) k = some inc' at chosen
      rw [show cs' nm = init ++ [inc'] by simp [cs'],
        TcpLayerTopRecoverable.incAt_snoc_of_lt init inc' k (by simp [inc']; omega)] at chosen
      have beyond : ¬ k < TcpLayerTopRecoverable.total init := by
        intro early
        rw [ite_eq_left early] at chosen
        exact newLast (incAt_mem init k inc' chosen)
      have oldRead : incAt (cs nm) k = some inc := by
        rw [hcs_nm, TcpLayerTopRecoverable.incAt_snoc_of_lt init inc k bound, ite_eq_right beyond]
      exact ⟨at_, row, inc, ⟨hslot, hne_cl, hinc_last, hrm⟩, rfl, rfl,
        by intro h; simpa only [hinc'_proto] using h, oldRead⟩
    · rw [show cs' (slotRecordId j r) = cs (slotRecordId j r) by
        simp [cs', hslot_ne_nm j r different old.1]] at chosen
      exact ⟨j, r, c, old, rfl, rfl, id, chosen⟩
  have hRows' : RowsInv mem laws config key none s' cs' (l ++ es) :=
    (hrows.keep (gen := hs'_gen) (complete := complete) (recipient := recipient) (floor := floor) (fun j g hmem => by
        rw [hnames_iff] at hmem
        exact hmem)
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
      rows := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hrows.rows at_ row hslot).of_reads rfl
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
      listen_start_clean := hlisten_clean'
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
                    congestion_wf := ⟨Nat.le_trans hcm f26.1, f26.2.1, f26.2.2⟩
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
          (hlisten_clean' n ((hnames_iff n).mpr hn)) hc0
          (fun hnc => by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hi | rfl
              · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi) hnc
              · rw [hinc'_proto] at hnc ⊢; exact hrows.all_syns_ws nm hn inc hinc_mem hnc
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hrows.all_syns_ws n hn c0 hc0 hnc)
        obtain ⟨net0, _, _, htr0⟩ := (hreads'.1 n ((hnames_iff n).mpr hn)).incOk c0 hc0
        exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1⟩
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact absurd rfl hne
          · exact hrows.unique_tcb at_ i2 row r2 hne hslot hs2 hft1 hft2
        · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2⟩
          · exact hrows.unique_tcb i1 at_ r1 row hne hs1 hslot hft1 hft2
          · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · exact hrows.reopen_saved_sync at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hftw
        · exact hrows.reopen_saved_sync j rj c0 ha0 hftw })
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
        · rw [hinc'_proto] at hne
          exact owedHeld_frame
            (hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne)
            (fun ready => ready.imp how id)
            (by rw [hf_clk]; exact hclk_le) (by rw [hinc'_proto])
            rfl rfl rfl rfl rfl rfl rfl rfl
        · exact owedHeld_mono (hdue.owed_conn_replies j rj c0 ha0 hne)
            (by rw [hf_clk]; exact hclk_le)
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hss hnot_ss
        · rw [hf_clk]
          exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h => ⟨h.1, h.2.imp id (fun hfar => hfar.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with ⟨ha1, ho1⟩ | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl ⟨ha1, how ho1⟩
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
          exact ⟨hlt, hdisj.imp (fun h1 => h1.imp how id) (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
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
          exact ⟨fun heq => (h1 heq).imp (fun h => h.imp how id) (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp (fun h => h.imp how id) (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun hz3 => hz3.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with (ho | hcd) | d2 | d3 | d4
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha hq huna hbuf hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq huna hbuf hfree with ho | hc
          · exact Or.inl (how ho)
          · exact Or.inr hc
        · exact hdue.fin_queued_ready j rj c0 ha0 hq huna hbuf hfree
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with (ho | hcd) | d2 | d3
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact how (hdue.pending_reset_tracked at_ row hslot hnr)
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact False.elim (hnp (by rw [hinc'_ent]; exact (TcpProtoSpec.NoPendingEndpointObligations.withCookie hno' _)))
        · obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 ha0 hnp
          exact ⟨hp1, hrep_owed_true hp2⟩ }
  have hRel' : TcpTopRel mem laws config key none s' (l ++ es) (h ++ xs) :=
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
  exact ⟨.Done, s', harr, trivial, Or.inl ⟨es, hRel', hAt, hOT, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

#print axioms arrive_icmp_path_mtu_cong

end TcpLayerTopHandshakeArriveIcmp
