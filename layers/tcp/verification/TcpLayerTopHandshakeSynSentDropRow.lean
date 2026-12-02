import TcpLayerTopStreamClosed
import TcpLayerTopHandshakeSynSentDropSpec
import TcpLayerTopHandshakeHostLog
import TcpLayerTopInv
import TcpLayerTopHandshakeSynSentOwed
import TcpLayerTopHandshakeReclaim
import TcpProtoSpec.SendStream
import RfcFormTcpUniq
import TcpProtoSpec.Progress

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: the row still matches its log after a drop

RFC 9293 §3.10.7.3 drops a segment that reaches a SYN-SENT connection in three
cases: an unacceptable ACK with RST set, a RST without an acceptable ACK, and a
segment with neither SYN nor RST. The Rust (`arrive.Conn.arrive_syn_sent`)
leaves the row as it was except `owes := true`, after the arrival step moved
its clock (`row.now`). The log gains `.received x m` with `.dropSilent`.

`rowMatchesInc_snoc_synSent_drop`: `RowMatchesInc` holds for the stepped row
against the extended incarnation, given `NoPendingEndpointObligations` of the
extended log (from
`TcpLayerTopHandshakePreEstRxTrace.endpointTraceUntimed_preEst_rx_stayLive`)
and that the clock did not go back.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakePreEstRxTrace
open TcpLayerTopHandshakeSynSentDropSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDropRow

/-- No timestamp state exists before the peer's SYN is processed: TS.Recent
starts from the peer's SYN (RFC 7323 section 4.3). -/
theorem tsState_none_of_peerSyn_none (a : Agreed) :
    ∀ (p : List Event), peerSyn p = none → tsState a p = none := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hps
    have hp := TcpLayerTopHandshakeSynSentOwed.peerSyn_none_of_snoc hps
    have ih' := ih hp
    unfold tsState at ih' ⊢
    rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
    cases e with
    | received x =>
      have hx := TcpLayerTopHandshakeSynSentOwed.peerSyn_snoc_received_none hps
      simp [tsStep, rxEffect, hp, hx]
    | sent t => simp [tsStep]
    | _ => simp [tsStep]

theorem peerSyn_none_of_phase {a : Agreed} {p : List Event}
    (h : phase a p = .synSent ∨ phase a p = .start) : peerSyn p = none := by
  cases hp : peerSyn p with
  | none => rfl
  | some r =>
    exfalso
    have h2 : phase a p = .synchronized ∨ phase a p = .synReceived := by
      unfold phase
      simp only [hp, Option.isSome_some, Bool.true_and]
      split <;> simp
    rcases h with h | h <;> rcases h2 with h2 | h2 <;> rw [h] at h2 <;> cases h2

/-- The incarnation of a SYN-SENT row has not processed the peer's SYN. -/
theorem peerSyn_none_of_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hss : row.state = .SynSent) (hm : RowMatchesInc lwB lwE l nm row inc) :
    peerSyn inc.proto = none := by
  apply peerSyn_none_of_phase (a := inc.agreed)
  rw [hm.phase_eq]
  unfold rowPhase
  rw [hss]
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A SYN-SENT row cannot carry a sent FIN. -/
theorem fin_unsent_of_synSent {Bf Rn Secret : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolerance : Nat}
    (state : row.state = .SynSent) (matched : RowMatchesInc lwB lwE l nm row inc)
    (valid : ValidTraceUntimed cfgOf secret net tolerance inc.agreed inc.proto) :
    ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
  have peer := peerSyn_none_of_synSent state matched
  have fin := TcpProtoSpec.SendStream.ourFinSeq_none_of_peerSyn_none
    valid.2.2.2.2.2.2.2.2.2.2 (by rw [peer]; rfl)
  have four : HasFourTuple row.state := by rw [state]; trivial
  intro at' sent
  have recorded := (matched.fin_sent_iff four).1 at' sent
  rw [fin] at recorded
  cases recorded

#print axioms fin_unsent_of_synSent

/-- A live SYN-SENT row has no queued FIN either. A CLOSE before the peer's SYN
would have ended the incarnation. -/
theorem fin_none_of_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (state : row.state = .SynSent) (matched : RowMatchesInc lwB lwE l nm row inc)
    (calls : UserCallsStateOk inc.agreed (entries inc.log) inc.start.isReopened)
    (closes : CloseCallOk inc.agreed (entries inc.log) inc.start.isReopened) :
    row.send.fin = .None := by
  by_contra hasFin
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨entry, member, close⟩ := List.any_eq_true.mp ((matched.fin_called_iff four).mp hasFin)
  have found : ∃ i time : Nat, (entries inc.log)[i]? = some (Entry.user time .close) := by
    obtain ⟨i, indexed⟩ := List.mem_iff_getElem?.mp member
    cases entry <;> simp [Entry.closeCall] at close
    case user time call =>
      cases call <;> simp [Entry.closeCall] at close
      exact ⟨i, time, indexed⟩
  obtain ⟨i, time, indexed⟩ := found
  let trace := entries inc.log
  have before : (trace.take i, Entry.user time .close) ∈ prefixes trace := by
    have taken : trace.take (i + 1) = trace.take i ++ [.user time .close] := by
      rw [List.take_add_one, indexed, Option.toList_some]
    have inPrefix : (trace.take i, Entry.user time .close) ∈ prefixes (trace.take (i + 1)) := by
      rw [taken, TcpLayerTopHandshakeUserTrace.prefixes_snoc]
      simp
    have extended := TcpProtoSpec.SendStream.prefixes_append _ (trace.drop (i + 1)) inPrefix
    simpa only [List.take_append_drop] using extended
  have prefixPeer : peerSyn (proj (trace.take i)) = none := by
    have fullPeer := peerSyn_none_of_synSent state matched
    have traceSplit : inc.proto = proj (trace.take i) ++ proj (trace.drop i) := by
      rw [← TcpProtoSpec.SendStream.proj_append, List.take_append_drop]
      rfl
    rw [traceSplit] at fullPeer
    unfold peerSyn rxs at fullPeer ⊢
    rw [List.filterMap_append, List.find?_append] at fullPeer
    cases foundPeer : (List.filterMap Event.rx? (proj (trace.take i))).find? _ with
    | none => rfl
    | some p => simp [foundPeer] at fullPeer
  have phase := TcpLayerTopHandshakeSynSentOwed.phase_ne_synced_of_peerSyn_none
    (a := inc.agreed) prefixPeer
  have live := (calls _ before).1
  have later := (matched.no_pending_obl.2.2.2.2.1 i time indexed live phase).1
  obtain ⟨j, t, _, closed⟩ := (closes.2 i time indexed live phase).1 later
  have recorded : Event.closed t .userClose ∈ inc.proto :=
    List.mem_filterMap.mpr ⟨.wire (.closed t .userClose), List.mem_of_getElem? closed, rfl⟩
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp recorded
  have endedTrace : ended inc.proto = true := by
    unfold ended
    exact List.any_eq_true.mpr ⟨(inc.proto.take k, .closed t .userClose),
      TcpProtoSpec.HostCalls.Uniq.mem_withPrefix_of_getElem? inc.proto at_, rfl⟩
  rw [matched.not_ended] at endedTrace
  cases endedTrace

#print axioms fin_none_of_synSent

open TcpLayerTopHandshakeUserTrace (getElem?_snoc_lt take_snoc_le) in
/-- A stall of `y` that runs to the end of the log runs on over a dropped segment. -/
theorem sameStall_snoc_drop {M : Type} {x : Rx} (hact : x.d.action = .dropSilent) (a : Agreed)
    (tr : List (Entry M)) (m : RecvMore) (y : UInt32) (k : Nat)
    (hst : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [Entry.received x m]) y k (tr ++ [Entry.received x m]).length := by
  have hne := ne_process_of_drop hact
  obtain ⟨hk, h2, h3⟩ := hst
  have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
  have hfull : sndState a (proj ((tr ++ [Entry.received x m]).take (tr.length + 1))) =
      sndState a (proj (tr.take tr.length)) := by
    rw [List.take_of_length_le (by simp), proj_snoc_rx, sndState_snoc_np hne, List.take_length]
  refine ⟨by rw [hlen]; omega, ?_, ?_⟩
  · intro l hkl hl
    rw [hlen] at hl ⊢
    rw [hfull]
    by_cases hle : l ≤ tr.length
    · rw [take_snoc_le _ _ hle]; exact h2 l hkl hle
    · have hl' : l = tr.length + 1 := by omega
      subst hl'
      rw [hfull]
      exact ⟨(h2 tr.length (Nat.le_of_lt hk) le_rfl).1, rfl⟩
  · intro l r m' hkl hl hget hack hproc
    rw [hlen] at hl
    by_cases hlt : l < tr.length
    · rw [getElem?_snoc_lt hlt] at hget
      rw [take_snoc_le _ _ (Nat.le_of_lt hlt), take_snoc_le _ _ (show l + 1 ≤ tr.length by omega)]
      exact h3 l r m' hkl hlt hget hack hproc
    · have hl' : l = tr.length := by omega
      subst hl'
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Entry.received.injEq] at hget
      obtain ⟨rfl, -⟩ := hget
      exact absurd hproc hne

theorem rowMatchesInc_snoc_synSent_drop {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} (n' : U64)
    (hss : row.state = .SynSent)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hact : x.d.action = .dropSilent)
    (hce : x.d.ceHonored = false)
    (hout : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened)
    (hn' : row.now.val ≤ n'.val) :
    RowMatchesInc lwB lwE (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)]) nm
      { row with now := n', owes := true }
      ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg) := by
  have hne : x.d.action ≠ .process := ne_process_of_drop hact
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hss hm
  have hest : established inc.agreed inc.proto = false := by
    unfold established; simp [hps]
  have hnc : crossingSynAck inc.proto x = false := crossingSynAck_false_of_peerSyn_none hps x
  have hlog : ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg).log =
      inc.log ++ [.entry (.received x m)] := by
    show inc.carried ++ (inc.own ++ [.entry (.received x m)]) =
      (inc.carried ++ inc.own) ++ [.entry (.received x m)]
    rw [List.append_assoc]
  have hent : entries ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg).log =
      entries inc.log ++ [.received x m] := by
    rw [hlog, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto : ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg).proto =
      inc.proto ++ [.received x] := by
    show proj (entries ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg).log) =
      proj (entries inc.log) ++ [.received x]
    rw [hent, proj_snoc_rx]
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hnot : ∀ {P : Prop}, row.state ≠ .SynSent → P := fun h => absurd hss h
  have hsnd := sndState_snoc_np hne inc.agreed inc.proto
  have hfl := state_flags_snoc_np hne inc.agreed inc.proto
  have hset := settings_snoc_rx tcpEndpointConfig (entries inc.log) x m
  have hecn := ecn_snoc_np hne hnc inc.agreed
  have hprocf : (rxs (inc.proto ++ [.received x])).filter (fun r => r.d.action == .process) =
      (rxs inc.proto).filter (fun r => r.d.action == .process) := by
    rw [rxs_snoc_rx, List.filter_append]; simp [beq_process_false hne]
  have hd : demandedReply inc.agreed inc.proto x = none := by unfold demandedReply; rw [hact]
  have howed : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      owedReplies inc.agreed inc.proto := by
    rw [owedReplies_snoc_rx]; simp [TcpProtoSpec.owedStep, hact, hd, settleOwed_of_not_process _ hne]
  have hbs : ∀ t, bytesSent (inc.proto ++ [.received x]) t = bytesSent inc.proto t :=
    fun t => bytesSent_snoc_rx _ _ t
  have hts_none : tsState inc.agreed (inc.proto ++ [.received x]) = none :=
    tsState_none_of_peerSyn_none inc.agreed _ (by rw [peerSyn_snoc_np hne]; exact hps)
  refine
    { in_names := by
        rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
        exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hproto, ended_snoc_rx, ends_false_of_drop hact, Bool.or_false]; exact hm.not_ended
      not_awaiting_rst := by rw [hproto, awaitingRstClose_snoc_rx, hact]; rfl
      not_pending_abort := by rw [hproto]; exact pendingAbort_snoc_rx _ _ _
      no_abort_call := by rw [hent, any_abortCall_snoc_rx]; exact hm.no_abort_call
      no_owed_rst := fun o h => by
        apply hm.no_owed_rst o
        rw [hproto, howed] at h
        exact h
      no_pending_obl := by rw [hent]; exact hno'
      sent_le_now := fun t ht => by
        show bytesSent ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg).proto t =
          bytesSent ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg).proto n'.val
        rw [hproto, hbs, hbs, hm.sent_le_now t (Nat.le_trans hn' ht), hm.sent_le_now n'.val hn']
      pair_eq := fun h => hm.pair_eq h
      phase_eq := by rw [hproto, phase_snoc_np hne]; exact hm.phase_eq
      listening_eq := by rw [hent, listening_snoc_drop hact]; exact hm.listening_eq
      listen_sync := fun h => absurd (show row.state = .Listen from h) (by rw [hss]; intro h0; cases h0)
      syn_sent_syns := fun h s hs => hm.syn_sent_syns h s (by rw [hproto, ourSyns_snoc_rx] at hs; exact hs)
      syn_recv_passive := fun h => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_reopened := fun h => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_not_resumed := fun h => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_crossing_offer := fun h _ => absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      syn_recv_listen_carried := fun h =>
        absurd (show row.state = .SynReceived from h) (by rw [hss]; intro h0; cases h0)
      agreed_scaling_sync := fun _ h => hnot h
      agreed_sack_sync := fun _ h => hnot h
      repair_sack_sync := hm.repair_sack_sync
      live_sync := fun h => by
        obtain ⟨h1, h2⟩ := hm.live_sync h
        refine ⟨by rw [hent, connectionLive_snoc_drop hact]; exact h1, fun hs => ?_⟩
        rw [hlog, listens_snoc_rx]; exact h2 hs
      state_sync := fun h => by
        rw [hproto, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2]; exact hm.state_sync h
      fin_called_iff := fun h => by rw [hent, any_closeCall_snoc_rx]; exact hm.fin_called_iff h
      fin_in_closing := fun h => hm.fin_in_closing h
      fin_sent_iff := fun h => by rw [hproto, ourFinSeq_snoc_rx]; exact hm.fin_sent_iff h
      snd_sync := fun h hiss => by rw [hproto, hsnd, peerSyn_snoc_np hne]; exact hm.snd_sync h hiss
      unsent_syn_no_syns := fun h hmax => by
        rw [hproto, ourSyns_snoc_rx,
          peerSyn_snoc_rx_keep _ _ (Or.inr (by rw [hact]; intro he; cases he))]
        exact hm.unsent_syn_no_syns h hmax
      rcv_sync := fun _ h => hnot h
      rx_ack_window_sync := fun h => by
        rw [hproto, rxs_process_filter_snoc_np hne]; exact hm.rx_ack_window_sync h
      rx_urgent_sync := fun _ h => hnot h
      early_above_next := fun h => hm.early_above_next h
      kept_fin_backed := fun h => hm.kept_fin_backed h
      rx_urgent_floor := fun _ h => hnot h
      agreed_sync := fun _ h => hnot h
      our_syns_ws := fun hcr => by
        rw [hproto, crossingSyns_snoc_np hne] at hcr
        rw [hproto, ourSyns_snoc_rx]; exact hm.our_syns_ws hcr
      syn_unacked_syn_acks := fun _ _ hns => absurd hss hns
      syn_ack_ts_offer := fun _ _ hns => absurd hss hns
      stream_closed := hm.stream_closed.append_eq rfl hent
        (by intro e he; rw [List.mem_singleton] at he; subst he; exact hne)
      unacked_rx_le := unackedRxLe_quiet hm.unacked_rx_le (fun h => h) (fun h => h)
        (fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩) [.received x] hproto (fun r hr => by
          simp only [List.mem_singleton, TcpProtoSpec.Event.received.injEq] at hr
          subst hr
          unfold TcpProtoSpec.Rx.taken
          simp [hne])
      crossing_offers := fun h he hcr hst => by
        have hcas : crossingAckSeen (inc.proto ++ [.received x]) = crossingAckSeen inc.proto :=
          TcpProtoSpec.Progress.crossingAckSeen_snoc_np _ x hne
        rw [hproto, established_snoc_np hne] at he
        rw [hproto, crossingSyns_snoc_np hne] at hcr
        rw [hproto] at hst
        unfold crossingOptionsSettled at hst
        rw [hcas, ourSyns_snoc_rx, peerSyns_snoc_np hne hnc] at hst
        rw [hproto, ourSyns_snoc_rx, peerSyns_snoc_np hne hnc]
        exact hm.crossing_offers h he hcr hst
      ts_sync := fun h hon => by
        obtain ⟨-, t2, t3, t4, t5, t6, -⟩ := hm.ts_sync h hon
        refine ⟨fun hn => absurd hss hn, t2, Nat.le_trans t3 hn', ?_, ?_, ?_, ?_⟩
        · intro t; simp only [hproto, hbs]; exact t4 t
        · simp only [hproto, hbs]; exact t5
        · intro t ht; simp only [hproto, hbs]; exact t6 t ht
        · intro tc htc; rw [hproto, hts_none] at htc; cases htc
      settings_sync := by
        rw [hent, hset.1, hset.2.1, hset.2.2.1, hset.2.2.2.1, hset.2.2.2.2.1, hset.2.2.2.2.2.1,
          hset.2.2.2.2.2.2.1, hset.2.2.2.2.2.2.2.1, hset.2.2.2.2.2.2.2.2]
        exact hm.settings_sync
      cong_sync := fun _ he => by
        rw [hproto, established_snoc_np hne, hest] at he; exact absurd he (by decide)
      cubic_sync := fun four _ active => by
        have prior := (hm.cubic_sync four (by rw [hss]; intro impossible; cases impossible) active).1
        rw [hest] at prior
        cases prior
      ecn_sync := fun h => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync h
        rw [hproto, hent, hecn.1, hecn.2.1, hecn.2.2.1, hecn.2.2.2, eceOn_snoc_rx hce hne,
          reducedThisWindow_snoc_np hne, peerSyn_snoc_np hne]
        refine ⟨e1, e2, e3, e4, e5, e6, e7, fun htw i y m' hi hproc hece hmay hred c hc hcw hno => ?_,
          TcpLayerTopInv.reductionWindow_keep e10 (TcpLayerTopInv.lro_snoc_received _ _ _ _)
            (TcpLayerTopInv.sentNew_snoc_rx_kept _ _ _ _) (ackedStreamOffset_snoc_np hne _ _)
            rfl rfl rfl rfl id rfl⟩
        have hil : i < (entries inc.log).length := by
          rcases Nat.lt_or_ge i (entries inc.log).length with hlt | hge
          · exact hlt
          · exfalso
            have hlen : i < (entries inc.log ++ [Entry.received x m]).length :=
              (List.getElem?_eq_some_iff.mp hi).1
            have hieq : i = (entries inc.log).length := by simp at hlen; omega
            subst hieq
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hi
            obtain ⟨rfl, -⟩ := hi
            exact hne hproc
        rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hil] at hi
        rw [TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hil)] at hmay hred hc
        rw [TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction _ _ _ _ rfl hil]
        refine e9 htw i y m' hi hproc hece hmay hred c hc hcw fun j hij hjl e' he' => ?_
        exact hno j hij (by simp; omega) e'
          (by rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hjl]; exact he')
      owed_sync := fun h r hr => by
        rw [hproto, howed] at hr; exact hm.owed_sync h r hr
      receive_mss_ok := hm.receive_mss_ok
      path_room := fun e he t n hpe => by
        rw [hproto] at he
        rcases List.mem_append.mp he with he | he
        · exact hm.path_room e he t n hpe
        · rw [List.mem_singleton] at he; subst he; rcases hpe with h | h <;> cases h
      early_fin_below_edge := fun h => hm.early_fin_below_edge h
      syn_sent_edge := hm.syn_sent_edge
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_synSent hm hss (by rw [hproto, ourSyns_snoc_rx])
      syn_unacked_fin_sent := fun _ _ h => by
        rcases h with h | h
        · exact absurd (show row.state = .FinWait1 from h) (by rw [hss]; intro h0; cases h0)
        · exact absurd (show row.state = .Closing from h) (by rw [hss]; intro h0; cases h0)
      syn_unacked_no_text := fun _ _ h => absurd (show row.state = .FinWait1 from h) (by rw [hss]; intro h0; cases h0)
      syn_ack_peer_sync := fun _ hst => by
        exfalso
        have h1 : row.state = .SynReceived := hst
        rw [hss] at h1
        cases h1
      ecn_setup_syn_ack := fun h hecn' hu => by
        rw [hproto, peerSyns_snoc_np hne hnc]; exact hm.ecn_setup_syn_ack h hecn' hu
      urgent_sync := fun h => by
        rw [hent, urgentEndOffset_snoc_rx, hproto, ackedStreamOffset_snoc_np hne]
        exact hm.urgent_sync h
      alive_sync := fun h => by
        rw [hproto, keepAlivesUnanswered_snoc_np hne, lastKeepAliveTime_snoc_np hne,
          probesAnswered_snoc_np hne, hprocf]
        exact hm.alive_sync h
      ack_allowance_sync := fun _ h => hnot h
      ack_owed_read := fun _ h => hnot h
      ack_timer_unacked := fun _ h => hnot h
      syn_probe_unanswered := hm.syn_probe_unanswered
      tw_una_max := hm.tw_una_max
      tw_probe_clear := hm.tw_probe_clear
      tw_retransmit_clear := hm.tw_retransmit_clear
      settings_reads := by
        obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc.agreed
          inc.start.isReopened inc.start.isReopened (entries inc.log) [.received x m]
          (by simp [Entry.setting])
        rw [hent, e1, e2, e3]; exact hm.settings_reads
      probe_at_sync := (by
        have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inl hss)
        exact TcpLayerTopFrame.probeAt_far hfar)
      retrans_sync := fun h hlt => by
        have ho := hout hlt
        have hsl := stalledSince_snoc_drop hact inc.agreed (entries inc.log) m _ ho
        have hpt := probeTransmissions_snoc_drop hact inc.agreed (entries inc.log) m _ ho
        have hsndD : sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
            sndState inc.agreed (proj (entries inc.log)) := by
          rw [proj_snoc_rx, sndState_snoc_np (ne_process_of_drop hact)]
        obtain ⟨r1, r0, r2, r3⟩ := hm.retrans_sync h hlt
        refine ⟨by rw [hent, hsl]; exact r1, r0, fun hw => by
          rw [hent, TcpLayerTopInv.rtoProbeSince_snoc_received_np _ _ x m _
            (ne_process_of_drop hact) hsndD hpt]
          exact r2 hw, ?_⟩
        intro hadv hrep
        rw [hent, hset.2.2.2.2.2.1] at hrep
        obtain ⟨k, t, hst, hre, hk⟩ := r3 hadv hrep
        have hk1 : k < (entries inc.log).length := hst.elim (·.1) (·.1)
        refine ⟨k, t, ?_, ?_, ?_⟩
        · rw [hent]
          exact TcpLayerTopFrame.sameR1Stall_snoc_of_stall
            (sameStall_snoc_drop hact inc.agreed (entries inc.log) m _ k)
            (fun r mm e hp => ne_process_of_drop hact ((Entry.received.inj e).1 ▸ hp.2))
            (by unfold earliestOutstanding; rw [hsndD])
            (TcpLayerTopFrame.deferredRtoOrigin_snoc_rx_np _ _ x m (ne_process_of_drop hact) hsndD)
            (fun eoy => stalledSince_snoc_drop hact inc.agreed (entries inc.log) m _
              (TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding eoy))
            hst
        · rw [hent, TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hk1)]
          exact hre
        · rw [hent, TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hk1]
          exact hk
      rto_sync := fun h => by
        have hnest' : established inc.agreed (proj (entries inc.log) ++ [.received x]) = false := by
          show established inc.agreed (inc.proto ++ [.received x]) = false
          rw [established_snoc_np hne]; exact hest
        rw [hent, rtoAfter_snoc_rx_not_est _ _ _ _ _ hnest']
        exact hm.rto_sync h
      retrans_timer_ge_lastSend := fun h hr hlt t0 r0 hls => by
        rw [hent, lastSend_snoc_rx (hno := synRtoReinit_false_of_unestablished (by
          rw [TcpProtoSpec.SendStream.proj_append]
          show established inc.agreed (inc.proto ++ [.received x]) = false
          rw [established_snoc_np hne]; exact hest))] at hls
        exact hm.retrans_timer_ge_lastSend h hr hlt t0 r0 hls
      last_send_rto := fun _ he => by
        rw [hproto, established_snoc_np hne, hest] at he; exact absurd he (by decide)
      karn_sync := fun h => by
        obtain ⟨hk1, hk2, hk3⟩ := hm.karn_sync h
        refine ⟨fun hact' => ?_, fun hoff hna => ?_, fun hact' => hk3 hact'⟩
        · dsimp only
          rw [hent]
          obtain ⟨h1, h2, i, s, n, hi, hget, ht, hss', hso, hocc⟩ := hk1 hact'
          exact ⟨h1, h2, i, s, n, by simp; omega,
            by rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hi]; exact hget, ht,
            by rw [TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hi)]; exact hss',
            (sentOnce_snoc_rx _ _ x m hi s).mpr hso, hocc⟩
        · dsimp only at hk2 ⊢
          rw [hent]
          intro i s n hi hget hss' hso y hy1 hy2 hocc
          have hi' : i < (entries inc.log).length := by
            rcases Nat.lt_or_ge i (entries inc.log).length with hlt | hge
            · exact hlt
            · exfalso
              have hieq : i = (entries inc.log).length := by simp at hi; omega
              subst hieq
              simp at hget
          rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hi'] at hget
          rw [TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hi')] at hss'
          have hso0 := (sentOnce_snoc_rx _ _ x m hi' s).mp hso
          rcases hk2 hoff hna i s n hi' hget hss' hso0 y hy1 hy2 hocc with
            ⟨k, t, r, hik, hkl, hk⟩ | ⟨k, e, hik, hkl, hk, he⟩
          · exact Or.inl ⟨k, t, r, hik, by simp; omega,
              by rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hkl]; exact hk⟩
          · refine Or.inr ⟨k, e, hik, by simp; omega,
              by rw [TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hkl]; exact hk, ?_⟩
            rw [TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hkl)]
            exact he
      sent_before := fun h y h1 h2 => by
        rw [hproto, sentBefore_snoc_np hne]; exact hm.sent_before h y h1 h2
      written_eq := fun h => by
        rw [hent, written_snoc_rx, sentNew_snoc_rx]; exact hm.written_eq h
      send_buf_bytes := fun h => by
        rw [hent, sendStream_snoc_rx]; exact hm.send_buf_bytes h
      recv_buf_bytes := fun _ h => hnot h
      recv_early_bytes := fun _ h => hnot h }

end TcpLayerTopHandshakeSynSentDropRow
