import TcpLayerTopHandshakeSynSentDropSpec
import TcpLayerTopHandshakeHostSpecs

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: the row still matches its log after a drop

RFC 9293 §3.10.7.3 drops a segment that reaches a SYN-SENT connection in three
cases: an unacceptable ACK with RST set, a RST without an acceptable ACK, and a
segment with neither SYN nor RST. The Rust (`arrive.Conn.arrive_syn_sent`)
leaves the row as it was except `owes := true`, after the arrival step moved
its clock (`row.now`). The log gains `.received x m` with `.dropSilent`.

`rowMatchesInc_snoc_synSent_drop`: `RowMatchesInc` holds for the stepped row
against the extended incarnation. Two facts come from the caller:
* `NoPendingEndpointObligations` of the extended log (from
  `TcpLayerTopHandshakePreEstRxTrace.endpointTraceUntimed_preEst_rx_stayLive`);
* `TsSyncAt` of the stepped row, the `ts_sync` clause at the new clock.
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

/-- The `ts_sync` clause of `RowMatchesInc` (after its two guards). -/
def TsSyncAt {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  (row.state ≠ .SynSent → (tsState inc.agreed inc.proto).isSome = true) ∧
  row.send_cold.ts_bytes.val < 2147483648 ∧
  row.send_cold.ts_bytes_at.val ≤ row.now.val ∧
  (∀ t, bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1)) < 2147483648) ∧
  (row.send_cold.ts_bytes_at.val = row.now.val →
    bytesSent inc.proto row.now.val -
      (if row.now.val = 0 then 0 else bytesSent inc.proto (row.now.val - 1)) ≤
      row.send_cold.ts_bytes.val) ∧
  (row.send_cold.ts_bytes_at.val < row.now.val →
    bytesSent inc.proto row.now.val =
      (if row.now.val = 0 then 0 else bytesSent inc.proto (row.now.val - 1))) ∧
  ∀ tc, tsState inc.agreed inc.proto = some tc →
    tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
    tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
    tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
    (tc.st.tsRecentValid = false →
      TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
    row.last_ack_sent.val ≤ row.recv.next.val ∧
    row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824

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

open TcpLayerTopHandshakeUserTrace (getElem?_snoc_lt take_snoc_le) in
/-- A stall of `y` that runs to the end of the log runs on over a dropped segment. -/
theorem sameStall_snoc_drop {M : Type} {x : Rx} (hact : x.d.action = .dropSilent) (a : Agreed)
    (tr : List (Entry M)) (m : RecvMore) (y : UInt32) (k : Nat)
    (hst : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.received x m]) y k (tr ++ [.received x m]).length := by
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

open TcpLayerTopHandshakeUserTrace (getElem?_snoc_lt take_snoc_le) in
/-- Karn's bookkeeping does not look at a received segment. -/
theorem karn_snoc_drop {M : Type} {x : Rx} (a : Agreed) (tr : List (Entry M)) (m : RecvMore)
    {act : Bool} {una kseq kmax kat : Nat} {soff : Prop}
    (hk1 : act = true →
      una < kseq ∧ kseq ≤ kmax ∧
      ∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧ s.t = kat ∧
        streamSend a (proj (tr.take i)) s.seg = true ∧ sentOnce a tr i s ∧
        occupies s.seg (UInt32.ofNat (kseq - 1)) = true)
    (hk2 : soff → act = false →
      ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
        streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
        ∀ y : Nat, una ≤ y → y < kmax → occupies s.seg (UInt32.ofNat y) = true →
          (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
          (∃ k e, i < k ∧ k < tr.length ∧ tr[k]? = some e ∧
            match e with
            | .lossDetected _ _ | .timerExpired _ => True
            | .sent z _ => ∃ y', retransmits a (proj (tr.take k)) z.seg y' = true
            | _ => False)) :
    (act = true →
      una < kseq ∧ kseq ≤ kmax ∧
      ∃ i s n, i < (tr ++ [.received x m]).length ∧ (tr ++ [.received x m])[i]? = some (.sent s n) ∧
        s.t = kat ∧ streamSend a (proj ((tr ++ [.received x m]).take i)) s.seg = true ∧
        sentOnce a (tr ++ [.received x m]) i s ∧
        occupies s.seg (UInt32.ofNat (kseq - 1)) = true) ∧
    (soff → act = false →
      ∀ i s n, i < (tr ++ [.received x m]).length → (tr ++ [.received x m])[i]? = some (.sent s n) →
        streamSend a (proj ((tr ++ [.received x m]).take i)) s.seg = true →
        sentOnce a (tr ++ [.received x m]) i s →
        ∀ y : Nat, una ≤ y → y < kmax → occupies s.seg (UInt32.ofNat y) = true →
          (∃ k t r, i < k ∧ k < (tr ++ [.received x m]).length ∧
            (tr ++ [.received x m])[k]? = some (.rtt t r)) ∨
          (∃ k e, i < k ∧ k < (tr ++ [.received x m]).length ∧ (tr ++ [.received x m])[k]? = some e ∧
            match e with
            | .lossDetected _ _ | .timerExpired _ => True
            | .sent z _ => ∃ y', retransmits a (proj ((tr ++ [.received x m]).take k)) z.seg y' = true
            | _ => False)) := by
  constructor
  · intro hact'
    obtain ⟨h1, h2, i, s, n, hi, hget, ht, hss, hso, hocc⟩ := hk1 hact'
    exact ⟨h1, h2, i, s, n, by simp; omega, by rw [getElem?_snoc_lt hi]; exact hget, ht,
      by rw [take_snoc_le _ _ (Nat.le_of_lt hi)]; exact hss, (sentOnce_snoc_rx a tr x m hi s).mpr hso,
      hocc⟩
  · intro hoff hna i s n hi hget hss hso y hy1 hy2 hocc
    have hi' : i < tr.length := by
      rcases Nat.lt_or_ge i tr.length with h | h
      · exact h
      · exfalso
        have hieq : i = tr.length := by simp at hi; omega
        subst hieq
        simp at hget
    rw [getElem?_snoc_lt hi'] at hget
    rw [take_snoc_le _ _ (Nat.le_of_lt hi')] at hss
    have hso0 := (sentOnce_snoc_rx a tr x m hi' s).mp hso
    rcases hk2 hoff hna i s n hi' hget hss hso0 y hy1 hy2 hocc with
      ⟨k, t, r, hik, hkl, hk⟩ | ⟨k, e, hik, hkl, hk, he⟩
    · exact Or.inl ⟨k, t, r, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk⟩
    · refine Or.inr ⟨k, e, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
      rw [take_snoc_le _ _ (Nat.le_of_lt hkl)]
      exact he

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
      (entries inc.log ++ [.received x m]) (inc.start == .reopened))
    (hts' : TsSyncAt { row with now := n', owes := true }
      ({ inc with own := inc.own ++ [.entry (.received x m)] } : Inc Msg)) :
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
  refine
    { in_names := by
        rw [toHostLog_append, TcpLayerTopHandshakeHostSpecs.names_append]
        exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hproto, ended_snoc_rx, ends_false_of_drop hact, Bool.or_false]; exact hm.not_ended
      not_awaiting_rst := by rw [hproto, awaitingRstClose_snoc_rx, hact]; rfl
      not_pending_abort := by rw [hproto]; exact pendingAbort_snoc_rx _ _ _
      no_abort_call := by rw [hent, any_abortCall_snoc_rx]; exact hm.no_abort_call
      no_owed_rst := fun o rest h => by
        apply hm.no_owed_rst o rest
        have hd : demandedReply inc.agreed inc.proto x = none := by unfold demandedReply; rw [hact]
        rw [hproto, owedReplies_snoc_rx] at h
        simpa [owedStep, hact, hd] using h
      no_pending_obl := by rw [hent]; exact hno'
      pair_eq := fun h => hm.pair_eq h
      phase_eq := by rw [hproto, phase_snoc_np hne]; exact hm.phase_eq
      listening_eq := by rw [hent, listening_snoc_drop hact]; exact hm.listening_eq
      listen_sync := fun h => absurd (show row.state = .Listen from h) (by rw [hss]; decide)
      syn_sent_syns := fun h s hs => hm.syn_sent_syns h s (by rw [hproto, ourSyns_snoc_rx] at hs; exact hs)
      syn_recv_passive := fun h => absurd (show row.state = .SynReceived from h) (by rw [hss]; decide)
      agreed_scaling_sync := fun _ h => hnot h
      live_sync := fun h => by
        obtain ⟨h1, h2⟩ := hm.live_sync h
        refine ⟨by rw [hent, connectionLive_snoc_drop hact]; exact h1, fun hs => ?_⟩
        rw [hlog, listens_snoc_rx]; exact h2 hs
      state_sync := fun h => by
        rw [hproto, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2]; exact hm.state_sync h
      fin_called_iff := fun h => by rw [hent, any_closeCall_snoc_rx]; exact hm.fin_called_iff h
      fin_in_closing := fun h => hm.fin_in_closing h
      fin_sent_iff := fun h => by rw [hproto, ourFinSeq_snoc_rx]; exact hm.fin_sent_iff h
      snd_sync := fun h hiss => by rw [hproto, hsnd]; exact hm.snd_sync h hiss
      unsent_syn_no_syns := fun h hmax => by rw [hproto, ourSyns_snoc_rx]; exact hm.unsent_syn_no_syns h hmax
      rcv_sync := fun _ h => hnot h
      rx_ack_window_sync := fun h => by
        rw [hproto, rxs_process_filter_snoc_np hne]; exact hm.rx_ack_window_sync h
      rx_urgent_sync := fun _ h => hnot h
      agreed_sync := fun _ h => hnot h
      our_syns_ws := fun hcr => by
        rw [hproto, crossingSyns_snoc_np hne] at hcr
        rw [hproto, ourSyns_snoc_rx]; exact hm.our_syns_ws hcr
      ts_sync := fun _ _ => hts'
      settings_sync := by
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
        rw [hent, hset.1, hset.2.1, hset.2.2.1, hset.2.2.2.1, hset.2.2.2.2.1, hset.2.2.2.2.2.1,
          hset.2.2.2.2.2.2.1, hset.2.2.2.2.2.2.2.1, hset.2.2.2.2.2.2.2.2]
        exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
      cong_sync := fun _ he => by
        rw [hproto, established_snoc_np hne, hest] at he; exact absurd he (by decide)
      ecn_sync := fun h => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hm.ecn_sync h
        rw [hproto, hent, hecn.1, hecn.2.1, hecn.2.2.1, hecn.2.2.2, eceOn_snoc_rx hce hne,
          reducedThisWindow_snoc_np hne]
        exact ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
      urgent_sync := fun h => by
        rw [hent, urgentEndOffset_snoc_rx, hproto, ackedStreamOffset_snoc_np hne]
        exact hm.urgent_sync h
      alive_sync := fun h => by
        rw [hproto, keepAlivesUnanswered_snoc_np hne, lastKeepAliveTime_snoc_np hne,
          probesAnswered_snoc_np hne, hprocf]
        exact hm.alive_sync h
      ack_allowance_sync := fun _ h => hnot h
      retrans_sync := fun h hlt => by
        have ho := hout hlt
        have hsl := stalledSince_snoc_drop hact inc.agreed (entries inc.log) m _ ho
        have hpt := probeTransmissions_snoc_drop hact inc.agreed (entries inc.log) m _ ho
        obtain ⟨r1, r2, r3⟩ := hm.retrans_sync h hlt
        refine ⟨by rw [hent, hsl]; exact r1, fun hw => by rw [hent, hpt]; exact r2 hw, ?_⟩
        intro hadv hrep
        rw [hent, hset.2.2.2.2.2.1] at hrep
        rcases r3 hadv hrep with hr | ⟨k, t, hst, hre, hk⟩
        · exact Or.inl hr
        · right
          refine ⟨k, t, ?_, ?_, ?_⟩
          · rw [hent]
            exact sameStall_snoc_drop hact inc.agreed (entries inc.log) m _ k hst
          · rw [hent, TcpLayerTopHandshakeUserTrace.take_snoc_le _ _ (Nat.le_of_lt hst.1)]
            exact hre
          · rw [hent, TcpLayerTopHandshakeUserTrace.getElem?_snoc_lt hst.1]
            exact hk
      rto_sync := fun h => by
        have hnest' : established inc.agreed (proj (entries inc.log) ++ [.received x]) = false := by
          show established inc.agreed (inc.proto ++ [.received x]) = false
          rw [established_snoc_np hne]; exact hest
        rw [hent, rtoAfter_snoc_rx_not_est _ _ _ _ _ hnest']
        exact hm.rto_sync h
      retrans_timer_ge_lastSend := fun h hr hlt t0 r0 hls => by
        rw [hent, lastSend_snoc_rx] at hls
        exact hm.retrans_timer_ge_lastSend h hr hlt t0 r0 hls
      karn_sync := fun h => by
        obtain ⟨hk1, hk2⟩ := hm.karn_sync h
        rw [hent]
        exact karn_snoc_drop inc.agreed (entries inc.log) m hk1 hk2
      sent_before := fun h y h1 h2 => by
        rw [hproto, sentBefore_snoc_np hne]; exact hm.sent_before h y h1 h2
      written_eq := fun h => by
        rw [hent, written_snoc_rx, sentNew_snoc_rx]; exact hm.written_eq h
      send_buf_bytes := fun h => by
        rw [hent, sendStream_snoc_rx]; exact hm.send_buf_bytes h
      recv_buf_bytes := fun _ h => hnot h
      recv_early_bytes := fun _ h => hnot h }

end TcpLayerTopHandshakeSynSentDropRow
