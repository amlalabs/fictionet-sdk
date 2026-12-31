import RfcFormTcpCalls.LastRules
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Timers.Tick.Close.Row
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
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Proto
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Note
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.ReportOn.Due
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.ReportOn.RowMatch
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Icmp.Trace.EndpointTraceUntimedSnocIcmpClosedAbort
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Late.AnsweredKept

/-! # TcpLayerTopHandshakeArriveIcmp: case 4: a matched ICMP error with reports on -/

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

/-! ## Case 4: Matched ICMP with `settings.reports = .On` (`[.host (.conn nm .icmp), .queueReport]`) -/

variable {M Bf Rn Rw Ow : Type}

theorem arrive_icmp_report_on {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row : conn.Conn Bf Rn) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (quoted_seq pos : U32 × U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr : Tcp.arrive_ready mem s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (_hnsyn : row.state = .SynSent → row.send.max ≠ row.send.iss)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.1.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hkind_eq : msg.kind.val = (tcpErroredOf e).type)
    (hcode_eq : msg.code.val = (tcpErroredOf e).code)
    {said : icmp.Reading}
    (reading : icmp.reading msg v6 = ok said)
    (ordinary : ∀ mtu, said ≠ .TooBig mtu)
    (hnq : !(!v6 && msg.kind.val == 4) = true)
    (hlift : seq.lift_seq row.send.una quoted_seq.1 = ok quoted_seq.2)
    (huna_le : row.send.una.val ≤ quoted_seq.2.val)
    (hpos_lt : quoted_seq.2.val < row.send.max.val)
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = true ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        if j = at_ then ok (some
          { row with
            changed := true, incarnation.soft_error := some msg,
            reports := { row.reports with
              icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
              pending := true } })
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Error p e)) := by
  let _ := pos
  let row' : conn.Conn Bf Rn :=
    { row with
      changed := true, incarnation.soft_error := some msg,
      reports := { row.reports with
        icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
        pending := true } }
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let rep : Report := .icmp ie.ipv6 ie.type ie.code
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right (callTime now) (r.latest l)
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
  let x2 : Tagged Msg := ⟨none, none, .entry (.report t rep)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let ev2 : CallsEv Msg := .queueReport nm t rep
  let es : List (CallsEv Msg) := [ev1, ev2]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1, .conn nm x2] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie, .report t rep] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie), .entry (.report t rep)])) = _
    rw [← List.append_assoc, entries_append2_icmp_report]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_append2_icmp_report]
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
    cases hv6 : v6 <;> simp [hv6] at hnq ⊢
    exact hnq
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    have := hf_i.iss_le_una; omega
  obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt_max
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hinf : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [hiss_eq]; rfl) huna_eq hnxt_eq hqseq
      (by have := hf_i.iss_min; have := hf_i.iss_le_una; omega)
      (by have := hf_i.una_le_next; have := hf_i.next_le_max; have := hf_i.max_lt_limit; omega)
      (span_of_room hf_i.send_room) hlift huna_le hpos_lt
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie, .report t rep]) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ⟨_, oldPmtu⟩, _⟩ := htrace
    exact icmpPathMtuOk_append_from_non_mtu_reading oldPmtu t ie [.report t rep]
      msg v6 reading ordinary hv6_eq hkind_eq hcode_eq
      (by intro i ti err; cases i <;> simp) (by intro ti limit; simp)
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_report
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le hnq_ie hinf pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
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
  have hreop' : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    exact incReopens_append2_same_proto init inc x1.ev x2.ev hinc'_proto h0
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) (.conn nm x1) := by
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
  have contextual : inc'.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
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
      have ha1 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
        unfold HostForm.activeOpen
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, lastCall]
      simp [hp1, hl1, ha1]
    · have htk : (inc.own ++ [x1.ev, x2.ev]).take (inc.own.length + 2) = inc.own ++ [x1.ev, x2.ev] :=
        List.take_of_length_le (by simp)
      rw [htk]
      have hl2 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
        rw [← List.append_assoc]; exact listens_append2_icmp_report _ t ie rep
      have ha2 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
        unfold HostForm.activeOpen
        rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
        simp [entries, x1, x2, lastCall]
      have hp2 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev, x2.ev]))) = proj (entries (inc.carried ++ inc.own)) := hinc'_proto
      simp [hp2, hl2, ha2]
  have hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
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
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  obtain ⟨prs, hprs_eq, hprs_nd, hprs_pend, hprs_mem⟩ := hRel.host_queue.pending_reports_match
  let prs' := upsertReport prs nm rep
  have hprs'_eq : pendingReports (l ++ es) = some prs' := by
    unfold pendingReports at hprs_eq ⊢
    rw [pendingReportsFrom_append, hprs_eq]
    rfl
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
  have hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' :=
    arrive_icmp_report_on_row_match hrows hslot hft hrm hiss_eq huna_eq hnxt_eq hno' hnames_iff haw_eq
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq]; exact a4, a5, by rw [hsub_ne n hne]; exact a6⟩
      passive_binding_sync := by rw [haw_eq]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun received passive => by
        rw [haw_eq]
        exact hm.syn_recv_listen_carried received passive }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [haw_eq] at h'; exact h'
      syn_recv_listen_carried := fun received passive => by
        have carried := hm.syn_recv_listen_carried received passive
        rw [haw_eq] at carried
        exact carried }
  -- `upsertReport` match for `row'`'s `rowPendingReports`
  have huniq_icmp : ∀ r1 r2, (nm, r1) ∈ prs → (nm, r2) ∈ prs →
      (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2 := by
    intro r1 r2 hm1 hm2 ⟨v1, k1, c1, hr1⟩ ⟨v2, k2, c2, hr2⟩
    obtain ⟨j1, rj1, hs1, hid1, hp1⟩ := (hprs_mem nm r1).mp hm1
    obtain ⟨j2, rj2, hs2, hid2, hp2⟩ := (hprs_mem nm r2).mp hm2
    have hj1 : j1 = at_ := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid1)
    have hj2 : j2 = at_ := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid2)
    subst j1; subst j2
    obtain ⟨_, _, _, hrow1⟩ := hs1; obtain ⟨_, _, _, hrow2⟩ := hs2; obtain ⟨_, _, _, hrow0⟩ := hslot
    rw [hrow0] at hrow1 hrow2
    obtain rfl := Option.some.inj (ok_inj hrow1)
    obtain rfl := Option.some.inj (ok_inj hrow2)
    subst hr1; subst hr2
    exact ((rowPendingReports_icmp row v1 k1 c1).mp hp1).2.trans
      ((rowPendingReports_icmp row v2 k2 c2).mp hp2).2.symm
  obtain ⟨hprs'_nd, hprs'_mem⟩ := upsertReport_icmp_spec prs nm ie.ipv6 ie.type ie.code hprs_nd huniq_icmp
  have hrow'_pend_mem : ∀ r0, r0 ∈ rowPendingReports row' ↔
      r0 = rep ∨ (r0 ∈ rowPendingReports row ∧ ¬ ∃ v6' k' c', r0 = .icmp v6' k' c') := by
    intro r0
    let newReport : conn.IcmpReport :=
      { active := true, ipv6 := v6, kind := msg.kind, code := msg.code }
    have sameQueue : rowPendingReports row' =
        rowPendingReports { row with reports.icmp := newReport } := rfl
    rw [sameQueue, rowPendingReports_replace_icmp row newReport rfl]
    simp only [newReport, rep, ie, hv6_eq, hkind_eq, hcode_eq]
  have hClk' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es) := by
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
      deferred_timers := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · deferred_tw (hRel.host_queue.deferred_timers at_ row hslot hne hcd)
        · deferred_tw (hRel.host_queue.deferred_timers j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol, hf_da]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf => by rw [hf_ro] at hf; cases hf
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        refine ⟨prs', hprs'_eq, hprs'_nd, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · refine ⟨fun _ hnil => ?_, fun _ => rfl⟩
            have hmem := (hrow'_pend_mem rep).mpr (Or.inl rfl)
            rw [hnil] at hmem; cases hmem
          · exact hprs_pend j rj hsj
        · intro n r0
          rw [hprs'_mem n r0]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨hm, hni⟩)
            · exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), rfl, (hrow'_pend_mem rep).mpr (Or.inl rfl)⟩
            · obtain ⟨j, rj, hsj, hid, hp⟩ := (hprs_mem n r0).mp hm
              by_cases hja : j = at_
              · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                subst hid
                exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), rfl,
                  (hrow'_pend_mem r0).mpr (Or.inr ⟨hp, fun hex => hni ⟨rfl, hex⟩⟩)⟩
              · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hp⟩
          · rintro ⟨j, rj, hsj, hid, hp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · subst hid
              rcases (hrow'_pend_mem r0).mp hp with rfl | ⟨hp0, hni⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨(hprs_mem nm r0).mpr ⟨at_, row, hslot, rfl, hp0⟩, fun ⟨_, hex⟩ => hni hex⟩
            · have hne_id := hslot_ne_nm j rj hja hsj
              exact Or.inr ⟨(hprs_mem n r0).mpr ⟨j, rj, hsj, hid, hp⟩, fun ⟨heq, _⟩ => hne_id (hid.trans heq)⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) := by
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
  have recipient : ∀ j r c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r c →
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
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ es) := by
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
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) :=
    (hrows.keep (gen := hs'_gen) (complete := complete) (recipient := recipient) (floor := floor)
      (paws := hrows.paws_used.last (inc' := inc') (fun n => (hnames_iff n).mp) hcs_nm (by simp [cs'])
        (fun n ne _ => by simp [cs', ne]) rfl)
      (sends := hrows.sends_covered.quiet (inc' := inc') (added := []) (fun n => (hnames_iff n).mp) hcs_nm
        (by simp [cs']) (fun n ne _ => by simp [cs', ne]) rfl
        (by rw [hinc'_proto, List.append_nil]))
      (kept := hrows.timers_kept.records_key currentFrame |>.append)
      (firsts := hrows.first_values.sends (inc' := inc') (added := []) (fun n => (hnames_iff n).mp) hcs_nm
        (by simp [cs']) (fun n ne _ => by simp [cs', ne]) rfl
        (by rw [hinc'_proto, List.append_nil])) (fun _ hmem => (hnames_iff _).mp hmem)
    { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_eq.trans h1, h2⟩
      listen_start_clean := hlistenClean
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
                have f23 := hf_i.retry_since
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
        have hnot_own_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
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
        obtain ⟨net0, _, _, htr0⟩ := (hreads'.1 n ((hnames_iff n).mpr hn)).incOk c0 hc0
        exact ⟨hack', finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls htr0.2.2.2.2.1 hend hack'⟩
      ungiven_places := hrows.ungiven_places.of_slot (new := row') hslot (.inl rfl)
        (fun j r => (hslot_cases j r).mp)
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
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads', hRows'.timers_kept⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      ⟨prs', hprs'_eq⟩, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [es, ev1, ev2]),
      hostChallengeThrottleOk_without_host_limit rfl,
      lastRulesOk_append hRel.kept.allowed.2.2.2.2.2.2 (by simp [es, ev1, ev2, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, ev2, x1, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [es, ev1, ev2, x1, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [es, ev1, ev2, x1, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hNb' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) :=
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
  have hDue' : DueInv deviceMtu mem laws s' cs' (l ++ es) :=
    arrive_icmp_report_on_due (inc' := inc') hdue hslot hne_cl hinc_last hrm hf_clk hclk_le
      rfl hinc'_proto (TcpLayerLetGo.answered_kept hinc'_ent (by simp) (by rw [hinc'_proto]; exact fun _ => id)) (by
        rw [hinc'_ent]
        exact (hdue.window_waits at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).host hrows (hRel.clock_inv.row_now_le at_ row hslot)
          ⟨hslot, hne_cl, hinc_last, hrm⟩ (es := [.icmp t ie, .report t rep]) (by simp [WaitQuiet]) (by simpa [Entry.time, ht_eq_eff] using hclk_le))
      hslot_cases hact_cases
  have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      only_logged := by
        rw [hthl]
        exact hRel.only_logged.append
          ((OnlyLogged.entry rfl).append
            (OnlyLogged.entry rfl))
      opened := by
        rw [hthl]
        exact hRel.opened.append
          ((NoOpenOrTimer.conn (by intro _ _ _ _ equal; cases equal)).append
            (NoOpenOrTimer.conn (by intro _ _ _ _ equal; cases equal))) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, ev2, x1,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (by rw [hf_clk, ht_eq_eff])
      ?_ ?_ ?_ hKept'.allowed.2.2.2.2.1 hKept'.allowed.2.2.2.2.2.2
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
      have hna_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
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
  have hStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
    refine ⟨cs', hreads', hRows', hNb', hDue', fun hrec => ?_⟩
    intro j rj hsj
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · have old := hrec.records at_ row hslot
      rw [hcs_nm] at old
      simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      refine ⟨?_, .of_open hne_cl⟩
      let incMid : Inc Msg := { inc with own := inc.own ++ [x1.ev] }
      have hmid : entries incMid.log = entries inc.log ++ [.icmp t ie] := by
        show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie)])) = _
        rw [← List.append_assoc, entries_snoc_icmp]; rfl
      have hlast : entries inc'.log = entries incMid.log ++ [.report t rep] := by
        rw [hinc'_ent, hmid]; simp
      have recMid : TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row incMid :=
        rowRecords_of_icmp_note row.changed row.soft_error row.reports old.snoc_last rfl
          (Or.inl ⟨t, ie, rfl⟩) rfl hmid (fun _ _ h => nomatch h)
      exact TcpLayerTopRowsInvPlus.LastRecords.snoc
        (rowRecords_of_icmp_note (inc' := inc') true (some msg)
          { row.reports with
            icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
            pending := true }
          recMid rfl (Or.inr (Or.inl ⟨t, rep, rfl⟩)) rfl hlast (fun _ _ h => nomatch h))
        (fun released waiting =>
          TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_quiet
            (event := .icmp t ie) (rest := [.report t rep]) (old.orphan_deadline inc (by simp) released waiting)
            hinc'_ent rfl rfl rfl rfl rfl)
        (old.retry.of_silent rfl rfl rfl rfl rfl id rfl hinc'_ent
          (fun e member => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl <;> rfl))
        (expiry := (old.expiry inc (by simp)).frame_entries rfl rfl hinc'_ent rfl
          (TcpLayerSynExpiry.activeOpen_frame hinc'_ent rfl)
          (by
            intro e member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl <;> simp [TcpLayerSynExpiry.Arm])
          (by rw [TcpLayerTopHandshakeIcmpTrace.rtoAfter_append2_icmp_report]))
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte]
      exact hrec j rj hsj
  exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_done harr hRel' hStep hAt hOT

#print axioms arrive_icmp_report_on

end TcpLayerTopHandshakeArriveIcmp
