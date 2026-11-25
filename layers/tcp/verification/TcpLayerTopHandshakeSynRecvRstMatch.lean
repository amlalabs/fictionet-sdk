import TcpLayerTopHandshakeConnRstStep
import TcpLayerTopHandshakeSynRecvRstObsEnd
import TcpLayerTopHandshakeSynRecvRstRx
import TcpLayerTopHandshakeSynRecvRstTrace
import TcpLayerTopCloseArriveOpenFinRfc

/-! # A SYN-RECEIVED row against its log after a bad ACK and its reset

RFC 9293 §3.10.7.4, fifth check, SYN-RECEIVED STATE: "If the segment
acknowledgment is not acceptable, form a reset segment
<SEQ=SEG.ACK><CTL=RST> and send it." The Rust leaves the row as it was but
for `owes` (which `RowMatchesInc` does not read,
`TcpLayerTopHandshakeConnRstSlots.rowMatchesInc_owes`); the record's log
gains the arrival (`RxAction.replyRst`) and the reset
(`TcpLayerTopHandshakeSynRecvRstRfc.replyRstTx`).

`rowMatchesInc_connRst_synRecv`: the row still matches the record's log
after both (`TcpLayerTopHandshakeConnRstStep.rstInc`), on the call log with
`CallsEv.connRstOwe`. The arrival moves the log's observers as any arrival
that is not processed does (`TcpLayerTopDataArriveRfcCore`'s `_snoc_nonProcess`
lemmas); the reset is quiet (`QuietRst`) and, holding every queued position
(`hheld`), moves none of them (`TcpLayerTopHandshakeSynRecvRstObs`,
`TcpLayerTopHandshakeSynRecvRstObsEnd`); the reset owed by the arrival is the
one sent (`TcpLayerTopHandshakeSynRecvRstTrace.connRst_after`).

The premises `hts_sync'` and `hece_sync'` are the timestamp and ECE facts of
the row against the log with the arrival, as
`TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel` takes them; `hno'`
is the log's endpoint obligations after both
(`TcpLayerTopHandshakeConnRstLog.connRst_hostReads`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept TcpLayerTopDataTake
open TcpLayerTopDataUserHelpers TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcHostRx TcpLayerTopDataRelOnTime TcpLayerTopDataAlign
open TcpLayerTopDataArriveRfcCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstMatch

open TcpLayerArrive (ofNat32)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)

/-- `outstanding` at SND.UNA while text or a SYN or FIN is unacknowledged. -/
private theorem outstanding_una (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, ← TcpProtoSpec.SerialEquivalence.inRange32_eq, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    rw [UInt32.toNat_sub, ofNat32, ofNat32]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  change decide ((UInt32.ofNat u - UInt32.ofNat u).toNat < (UInt32.ofNat m - UInt32.ofNat u).toNat) = true
  rw [hzero, hsub]; simp [hlt]

/-- The positions `rstHeld` declares held cover every queued position but the FIN. -/
theorem rstHeld_covers (a : Agreed) (p : List Event) :
    ∀ q, receiveState a p = some q → ∀ y ∈ q.queued,
      TcpLayerTopHandshakeSynRecvRstObs.rstHeld a p y = true ∨ q.fin = some y := by
  intro q hq y hy
  by_cases hf : q.fin = some y
  · exact Or.inr hf
  · left
    unfold TcpLayerTopHandshakeSynRecvRstObs.rstHeld
    rw [hq]
    simp [hy, hf]

/-- Two entries appended: indices before both read the old list. -/
private theorem getElem?_snoc2_lt {α : Type} {l : List α} {a b : α} {k : Nat} (hk : k < l.length) :
    ((l ++ [a]) ++ [b])[k]? = l[k]? := by
  rw [getElem?_snoc_lt (by simp; omega), getElem?_snoc_lt hk]

private theorem take_snoc2_of_le {α : Type} {l : List α} {a b : α} {k : Nat} (hk : k ≤ l.length) :
    ((l ++ [a]) ++ [b]).take k = l.take k := by
  rw [take_snoc_of_le (by simp; omega), take_snoc_of_le hk]

/-- An index of `(l ++ [a]) ++ [b]` holding neither `a` nor `b` is an index of `l`. -/
private theorem lt_of_snoc2 {α : Type} {l : List α} {a b y : α} {k : Nat}
    (h : ((l ++ [a]) ++ [b])[k]? = some y) (hna : y ≠ a) (hnb : y ≠ b) : k < l.length := by
  have hlt : k < ((l ++ [a]) ++ [b]).length := (List.getElem?_eq_some_iff.mp h).1
  simp only [List.length_append, List.length_singleton] at hlt
  by_contra hge
  rcases (show k = l.length ∨ k = l.length + 1 by omega) with rfl | rfl
  · simp at h; exact hna h.symm
  · simp at h; exact hnb h.symm

theorem rowMatchesInc_connRst_synRecv {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {net : Network} {t : Nat} {stamp : Option UInt32}
    {hold : UInt32 → Bool} {more : SendMore}
    (hst : row.state = .SynReceived)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hrn : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next)
    (hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826)
    (hheld : ∀ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q →
      ∀ y ∈ q.queued, hold y = true ∨ q.fin = some y)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (TcpLayerTopHandshakeConnRstStep.rstInc inc x m (replyRstTx net x.seg t stamp hold)
        more).log) inc.start.isReopened)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true) :
    let tx := replyRstTx net x.seg t stamp hold
    RowMatchesInc lwB lwE (l ++ [.connRstOwe t nm inc.pair x m tx more]) nm row
      (TcpLayerTopHandshakeConnRstStep.rstInc inc x m tx more) := by
  intro tx
  show RowMatchesInc lwB lwE (l ++ [.connRstOwe t nm inc.pair x m tx more]) nm row ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg)
  have hqr : QuietRst tx := quietRst_replyRst net x.seg t stamp hold
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne_ss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  -- The log after the arrival and the reset.
  have hlog2 : ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log = (inc.log ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] := by
    show inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)]) =
      ((inc.carried ++ inc.own) ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)]
    simp only [List.append_assoc]
  have hent2 : entries ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log = (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [hlog2, entries_snoc_entry, entries_snoc_entry]
  have hproto2 : ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
    show proj (entries ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log) = (proj (entries inc.log) ++ [.received x]) ++ [.sent tx]
    rw [hent2, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, proj_snoc_received]
  -- The log's state before and after.
  have hest0 : established inc.agreed inc.proto = false := by
    have h := hm.phase_eq
    unfold rowPhase at h; rw [hst] at h
    cases he : established inc.agreed inc.proto with
    | false => rfl
    | true => unfold phase at h; rw [he] at h; simp at h
  have hafter := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after net inc.agreed inc.proto x t stamp
    hold (owedReplies inc.agreed inc.proto) rfl hm.no_owed_rst hact hack hm.not_ended
  have hnar1 : awaitingRstClose (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakeSynRecvRstRx.awaitingRstClose_snoc_replyRst_rx _ _ hact
  have hnar1' : awaitingRstClose (proj (entries inc.log ++ [.received x m])) = false := by
    rw [proj_snoc_received]; exact hnar1
  have hrs1 : receiveState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      receiveState inc.agreed (inc.proto ++ [.received x]) :=
    TcpLayerTopHandshakeSynRecvRstObs.receiveState_snoc_quiet (a := inc.agreed)
      (p := inc.proto ++ [Event.received x]) (x := tx) hheld
  have hsnd2 : sndState inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      sndState inc.agreed inc.proto := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet (hq := hqr), sndState_snoc_nonProcess _ _ _ hne]
  -- Observers of the endpoint log.
  have hobs := TcpLayerTopHandshakeSynRecvRstRx.settings_observers_snoc_replyRst tcpEndpointConfig
    (entries inc.log) x m hact
  have hobsq := TcpLayerTopHandshakeSynRecvRstObsEnd.settings_observers_snoc_quiet
    (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
    (cfg := tcpEndpointConfig) (hnar := hnar1')
  have hstr := stream_calls_snoc_rx inc.agreed (entries inc.log) x m
  have hstrq := TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
  have hcong := cong_observers_snoc_nonProcess inc.agreed (entries inc.log) x m hne
  have hcongq := TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
  have hflags := state_flags_snoc_nonProcess_gen inc.agreed inc.proto x hne hq
  have hflagsq := TcpLayerTopHandshakeSynRecvRstObs.state_flags_snoc_quiet (a := inc.agreed)
    (p := inc.proto ++ [Event.received x]) (x := tx) (hq := hqr) hrs1
  have hecn := ecn_observers_snoc_nonProcess inc.agreed inc.proto x hne hnc
  have hecnq := TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet (a := inc.agreed)
    (p := inc.proto ++ [Event.received x]) (x := tx) (hq := hqr)
  have hrr := retrans_rto_snoc_nonProcess tcpEndpointConfig.rto inc.agreed (entries inc.log) x m hne
  have hrrq := TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
    (p := tcpEndpointConfig.rto)
  have hsnd_e1 : sndState inc.agreed (proj (entries inc.log ++ [.received x m])) =
      sndState inc.agreed inc.proto := by
    rw [proj_snoc_received, sndState_snoc_nonProcess _ _ _ hne]; rfl
  -- No record's awaited bound changes: neither host event is an OPEN.
  have hawait : awaitsAt nm (toHostLog (l ++ [.connRstOwe t nm inc.pair x m tx more])) =
      awaitsAt nm (toHostLog l) := by
    rw [toHostLog_append, TcpLayerTopHandshakeConnRstHost.toHostLog_connRst,
      show ∀ (A : List (HostEv Msg)) (b c : HostEv Msg), A ++ [b, c] = (A ++ [b]) ++ [c] from
        fun A b c => by simp,
      awaitsAt_snoc_nonOpen nm nm _ _ rfl, awaitsAt_snoc_nonOpen nm nm _ _ rfl]
  refine
    { in_names := by
        rw [toHostLog_append, names_append]
        exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hproto2]; exact hafter.2.1
      not_awaiting_rst := by rw [hproto2]; exact hafter.2.2.1
      not_pending_abort := by rw [hproto2]; exact hafter.2.2.2.1
      no_abort_call := by
        rw [hent2, hobsq.2.2.2.2.2.2.2.2.2.2.2, hobs.2.2.2.2.2.2.2.2.2.2.2]; exact hm.no_abort_call
      no_owed_rst := fun o h => hm.no_owed_rst o (by rw [hproto2, hafter.1] at h; exact h)
      no_pending_obl := hno'
      sent_le_now := fun t0 ht0 => by
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (hq := hqr),
          TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (hq := hqr),
          bytesSent_snoc_rx, bytesSent_snoc_rx]
        exact hm.sent_le_now t0 ht0
      pair_eq := fun h => hm.pair_eq h
      phase_eq := by
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet (hq := hqr),
          phase_snoc_nonProcess _ _ _ hne]
        exact hm.phase_eq
      listening_eq := by
        rw [hent2, hobsq.2.2.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.2.2.1]; exact hm.listening_eq
      listen_sync := fun h => absurd (hst.symm.trans h) (by intro h0; cases h0)
      syn_sent_syns := fun h => absurd (hst.symm.trans h) (by intro h0; cases h0)
      syn_recv_passive := fun h => by
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.passiveOpen_snoc_quiet (hq := hqr),
          passiveOpen_snoc_rx]
        exact hm.syn_recv_passive h
      syn_recv_reopened := fun h hre => hm.syn_recv_reopened h hre
      syn_recv_listen_carried := fun hsr hop hftw => by
        have hph1 : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
          rw [entries_snoc_entry, proj_snoc_received, phase_snoc_nonProcess _ _ _ hne]
          show phase inc.agreed inc.proto ≠ .start
          rw [hm.phase_eq]; unfold rowPhase; rw [hst]; simp
        have hph2 : phase inc.agreed (proj (entries ((inc.log ++ [.entry (.received x m)]) ++
            [.entry (.sent tx more)]))) ≠ .start := by
          rw [entries_snoc_entry, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
            TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet (hq := hqr)]
          exact hph1
        have hlc : listenCarried inc.agreed ({ inc with own := (inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)] } : Inc Msg).log = listenCarried inc.agreed inc.log := by
          rw [hlog2, listenCarried_snoc_nonSetting hph2 (fun _ _ h => by cases h),
            listenCarried_snoc_nonSetting hph1 (fun _ _ h => by cases h)]
        rw [hlc, hawait]
        exact hm.syn_recv_listen_carried hsr hop hftw
      syn_recv_not_resumed := fun hsr => hm.syn_recv_not_resumed hsr
      path_room := fun e he t0 n hpm => by
        rw [hproto2, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at he
        rcases he with (he | rfl) | rfl
        · exact hm.path_room e he t0 n hpm
        · rcases hpm with h | h <;> cases h
        · rcases hpm with h | h <;> cases h
      syn_unacked_no_text := fun h1 h2 h3 => hm.syn_unacked_no_text h1 h2 h3
      agreed_scaling_sync := fun _ hne' => by
        rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, peerSyns_snoc_nonProcess _ _ hne hnc]
        exact hm.agreed_scaling_sync hft hne'
      live_sync := fun _ => by
        refine ⟨?_, fun hss => absurd hss hne_ss⟩
        dsimp only
        rw [hent2,
          TcpLayerTopHandshakeSynRecvRstObsEnd.connectionLive_snoc_quiet (a := inc.agreed)
            (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
            (hnar := hnar1'),
          TcpLayerTopHandshakeSynRecvRstRx.connectionLive_snoc_replyRst _ _ _ _ _ hact]
        exact (hm.live_sync hft).1
      state_sync := fun _ => by
        rw [hproto2, hflagsq.1, hflagsq.2.1, hflagsq.2.2.1, hflagsq.2.2.2,
          hflags.1, hflags.2.1, hflags.2.2.1, hflags.2.2.2]
        exact hm.state_sync hft
      fin_called_iff := fun _ => by
        rw [hent2, hobsq.2.2.2.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.2.2.2.1]
        exact hm.fin_called_iff hft
      fin_in_closing := fun h => hm.fin_in_closing h
      fin_sent_iff := fun _ => by
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.ourFinSeq_snoc_quiet (hq := hqr),
          ourFinSeq_snoc_rx]
        exact hm.fin_sent_iff hft
      snd_sync := fun _ hiss => by
        rw [hproto2, hsnd2]; exact hm.snd_sync hft hiss
      unsent_syn_no_syns := fun _ hmax => by
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet (hq := hqr),
          ourSyns_snoc_received]
        exact hm.unsent_syn_no_syns hft hmax
      rcv_sync := fun _ _ => by
        obtain ⟨rs, hrs, hnext, hfinD, hfinN, hpf, hsa1, hsa2, hqu⟩ := hm.rcv_sync hft hne_ss
        have hrs1' : receiveState inc.agreed (inc.proto ++ [.received x]) = some rs :=
          receiveState_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs)
        dsimp only
        rw [hproto2, hrs1,
          TcpLayerTopHandshakeSynRecvRstObs.peerFinSeq_snoc_quiet (a := inc.agreed)
            (p := inc.proto ++ [Event.received x]) (x := tx) hrs1,
          TcpLayerTopHandshakeSynRecvRstObs.sentAcks_snoc_quiet (hq := hqr),
          hrs1', peerFinSeq_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs), sentAcks_snoc_rx]
        refine ⟨rs, rfl, hnext, hfinD, hfinN, hpf, ?_, ?_, hqu⟩
        · intro w hw y hle hin
          by_cases hps : (peerSyn inc.proto).isSome = true
          · simp only [hps, ↓reduceIte, List.mem_filterMap] at hw
            obtain ⟨sa, hsa, hrw⟩ := hw
            rw [hrn rs hrs, hnext] at hrw
            obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrw
            rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
            change decide ((y - w.1).toNat < w.2) = true at hin
            change decide ((y - UInt32.ofNat row.recv.next.val).toNat <
              row.recv.edge.val - row.recv.next.val) = true
            rw [hw1] at hin
            simp only [decide_eq_true_eq] at hin ⊢
            omega
          · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hw
            exact hsa1 w hw y hle hin
        · intro sa hsa w hrw
          by_cases hps : (peerSyn inc.proto).isSome = true
          · simp only [hps, ↓reduceIte, List.mem_filterMap] at hsa
            obtain ⟨sa0, hsa0, hrw0⟩ := hsa
            rw [hrn rs hrs, hnext] at hrw0
            obtain ⟨hsa1', hsa2'⟩ := hsa2 sa0 hsa0 sa hrw0
            unfold remainingWindow at hrw
            rw [hsa1'] at hrw
            have hle_self : le32 (UInt32.ofNat row.recv.next.val) (UInt32.ofNat row.recv.next.val) = true := by
              simp [le32]
            have hsub_self : (UInt32.ofNat row.recv.next.val - UInt32.ofNat row.recv.next.val).toNat = 0 := by
              change ((UInt32.ofNat row.recv.next.val).toBitVec -
                (UInt32.ofNat row.recv.next.val).toBitVec).toNat = 0
              simp
            simp only [hle_self, ↓reduceIte, hsub_self, Nat.sub_zero] at hrw
            by_cases hpos : 0 < sa.2
            · simp only [hpos, ↓reduceIte] at hrw
              injection hrw with hw_eq
              subst hw_eq
              exact ⟨rfl, hsa2'⟩
            · simp only [hpos, ↓reduceIte] at hrw
              cases hrw
          · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hsa
            exact hsa2 sa hsa w hrw
      rx_ack_window_sync := fun _ => by
        rw [hproto2, TcpLayerTopTimersSendRfc.rxs_snoc_sent, rxs_process_ack_snoc_nonProcess _ _ hne]
        exact hm.rx_ack_window_sync hft
      rx_urgent_sync := fun _ hne' hnf => by
        rw [hproto2, hent2, TcpLayerTopHandshakeSynRecvRstObs.rcvUpOffset_snoc_quiet,
          rcvUpOffset_snoc_nonProcess _ _ _ hne, hstrq.2.2.2, hstr.2.2.2]
        exact hm.rx_urgent_sync hft hne' hnf
      early_above_next := fun _ => hm.early_above_next hft
      rx_urgent_floor := fun _ hne' hnf => by
        rw [hproto2, hent2, TcpLayerTopHandshakeSynRecvRstObs.rcvUpOffset_snoc_quiet,
          rcvUpOffset_snoc_nonProcess _ _ _ hne, hstrq.2.2.2, hstr.2.2.2]
        exact hm.rx_urgent_floor hft hne' hnf
      agreed_sync := fun _ hne' => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.agreed_sync hft hne'
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet (hq := hqr),
          established_snoc_nonProcess _ _ _ hne, hest0]
        exact ⟨a1, a2, a3, a4, a5, fun h => by cases h⟩
      our_syns_ws := fun hcr => by
        have hcr0 : crossingSyns inc.proto = false := by
          rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet (hq := hqr),
            crossingSyns_snoc_nonProcess _ _ hne] at hcr
          exact hcr
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet (hq := hqr),
          ourSyns_snoc_received]
        exact hm.our_syns_ws hcr0
      ts_sync := fun _ hs => by
        obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hm.ts_sync hft hs
        rw [hproto2]
        simp only [TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (hq := hqr), bytesSent_snoc_rx]
        refine ⟨fun hne' => ?_, p2, p3, p4, p5, p6, fun tc htc => ?_⟩
        · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr), Option.isSome_map]
          exact tsState_isSome_snoc_nonProcess _ _ _ hne (p1 hne')
        · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr)] at htc
          obtain ⟨tc1, htc1, rfl⟩ := Option.map_eq_some_iff.mp htc
          exact hts_sync' hs tc1 htc1
      settings_sync := by
        obtain ⟨s1, s2, s3, s3b, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
        rw [hent2]
        exact ⟨by rw [hobsq.1, hobs.1]; exact s1,
          by rw [hobsq.2.1, hobs.2.1]; exact s2,
          by rw [hobsq.2.2.1, hobs.2.2.1]; exact s3,
          s3b,
          by rw [hobsq.2.2.2.1, hobs.2.2.2.1]; exact s4,
          by rw [hobsq.2.2.2.2.1, hobs.2.2.2.2.1]; exact s5,
          fun hka => by rw [hobsq.2.2.2.2.1, hobs.2.2.2.2.1]; exact s6 hka,
          by rw [hobsq.2.2.2.2.2.1, hobs.2.2.2.2.2.1]; exact s7,
          by rw [hobsq.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.1]; exact s8,
          by rw [hobsq.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.1]; exact s9,
          by rw [hobsq.2.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.2.1]; exact s10⟩
      cong_sync := fun _ hest => by
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet (hq := hqr),
          established_snoc_nonProcess _ _ _ hne, hest0] at hest
        cases hest
      ecn_sync := fun _ => by
        obtain ⟨he1, he2, he3, -, he5, he6, he7, he8, he9⟩ := hm.ecn_sync hft
        rw [hproto2, hent2, hecnq.1, hecnq.2.1, hecnq.2.2.1, hecnq.2.2.2.1, hecnq.2.2.2.2,
          hecn.1, hecn.2.1, hecn.2.2.1, hecn.2.2.2, hcongq.2.2.2.2.2, hcong.2.2.2.2.2]
        refine ⟨he1, he2, he3, hece_sync', he5, he6, he7, he8, ?_⟩
        intro hntw'
        dsimp only
        intro i x0 m0 hi hpr hece hmay hred c hc hcw hnote
        have hlti : i < (entries inc.log).length :=
          lt_of_snoc2 hi
            (fun h => by injection h with hx _; subst hx; exact hne hpr)
            (fun h => by cases h)
        rw [getElem?_snoc2_lt hlti] at hi
        rw [take_snoc2_of_le (Nat.le_of_lt hlti)] at hmay hred hc
        rw [rtoAtReaction_snoc_nonReact _ _ _ _ i (by simp; omega) rfl,
          rtoAtReaction_snoc_nonReact _ _ _ _ i hlti rfl]
        exact he9 hntw' i x0 m0 hi hpr hece hmay hred c hc hcw
          (fun j hij hjlt e' hj => hnote j hij (by simp; omega) e'
            (by rw [getElem?_snoc2_lt hjlt]; exact hj))
      owed_sync := fun _ r hr => hm.owed_sync hft r (by rw [hproto2, hafter.1] at hr; exact hr)
      receive_mss_ok := fun h => hm.receive_mss_ok h
      syn_ack_peer_sync := fun _ hs huna => by
        rw [hproto2, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, peerSyn_snoc_nonProcess _ _ hne]
        exact hm.syn_ack_peer_sync hft hs huna
      ecn_setup_syn_ack := fun _ hecn' huna => by
        rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, peerSyns_snoc_nonProcess _ _ hne hnc]
        exact hm.ecn_setup_syn_ack hft hecn' huna
      urgent_sync := fun _ => by
        rw [hent2, hproto2, TcpLayerTopHandshakeSynRecvRstObsEnd.urgentEndOffset_snoc_sent,
          TcpLayerTopHandshakeSynSentDropSpec.urgentEndOffset_snoc_rx,
          TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet (hq := hqr),
          ackedStreamOffset_snoc_nonProcess _ _ _ hne]
        exact hm.urgent_sync hft
      alive_sync := fun _ => by
        have hka := TcpLayerTopHandshakeSynRecvRstObs.keepAlive_observers_snoc_quiet (a := inc.agreed)
          (p := inc.proto ++ [Event.received x]) (x := tx) (hq := hqr)
        rw [hproto2, hka.1, hka.2, TcpLayerTopTimersSendRfc.rxs_snoc_sent,
          TcpLayerTopHandshakeSynRecvRstObs.probesAnswered_snoc_quiet _ _ _ hqr,
          keepAlivesUnanswered_snoc_nonProcess _ _ _ hne, rxs_process_snoc_nonProcess _ _ hne,
          lastKeepAliveTime_snoc_nonProcess _ _ _ hne, probesAnswered_snoc_nonProcess _ _ _ hne]
        exact hm.alive_sync hft
      ack_allowance_sync := fun _ _ => by
        have halw : ackAllowance inc.agreed (inc.proto ++ [.received x]) =
            if (ackAllowance inc.agreed inc.proto).2 then (1, false)
            else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
          unfold ackAllowance
          rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet (hq := hqr), halw]
        have hle0 := (hm.ack_allowance_sync hft hne_ss).1
        split_ifs with hb
        · have hz := (hm.ack_allowance_sync hft hne_ss).2.1 hb
          rw [hz]; exact ⟨by decide, (fun h => by cases h), fun _ => Or.inl (by decide)⟩
        · exact ⟨by omega, (fun h => by cases h), fun _ => Or.inl (by omega)⟩
      retrans_sync := fun _ hlt => by
        have hss := hm.snd_sync hft (by omega)
        have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
          outstanding_una _ _ _ (by rw [hss.1]; rfl) hss.2.1 hss.2.2.1 hlt hflt_row.2.2
        have hout1 : outstanding (sndState inc.agreed (proj (entries inc.log ++ [.received x m])))
            (UInt32.ofNat row.send.una.val) = true := by rw [hsnd_e1]; exact hout
        obtain ⟨r1, r2, r3, r4⟩ := hm.retrans_sync hft hlt
        rw [hent2, hrrq.1 _ hout1, hrrq.2.1 _ hout1, hrr.1 _ hout, hrr.2.1 _ hout]
        refine ⟨r1, r2, r3, fun hrad hrep => ?_⟩
        rw [hobsq.2.2.2.2.2.1, hobs.2.2.2.2.2.1] at hrep
        obtain ⟨k, tk, hsame, hreach, hk⟩ := r4 hrad hrep
        have hkl : k < (entries inc.log).length := hsame.1
        refine ⟨k, tk, hrrq.2.2.2.1 _ k hout1 (hrr.2.2.1 _ k hout hsame), ?_,
          by rw [getElem?_snoc2_lt hkl]; exact hk⟩
        rw [take_snoc2_of_le (Nat.le_of_lt hkl)]; exact hreach
      rto_sync := fun _ => by
        rw [hent2, hrrq.2.2.2.2.1, hrr.2.2.2.1]; exact hm.rto_sync hft
      retrans_timer_ge_lastSend := fun _ hne_rt hlt t0 r0 hls => by
        rw [hent2, hrrq.2.2.2.2.2, hrr.2.2.2.2] at hls
        exact hm.retrans_timer_ge_lastSend hft hne_rt hlt t0 r0 hls
      karn_sync := fun _ => by
        obtain ⟨hk1, hk2⟩ := hm.karn_sync hft
        rw [hent2]
        refine ⟨fun hact_k => ?_, fun hoff hfa i s n hilt hi hss hso y hy1 hy2 hocc => ?_⟩
        · obtain ⟨h1, h2, i, s, n, hilt, hi, ht, hss, hso, hocc⟩ := hk1 hact_k
          refine ⟨h1, h2, i, s, n, by simp; omega, by rw [getElem?_snoc2_lt hilt]; exact hi, ht,
            by rw [take_snoc2_of_le (Nat.le_of_lt hilt)]; exact hss, ?_, hocc⟩
          unfold sentOnce at hso ⊢
          intro j hjlt hji z mz hj hss' y hy hall
          have hjlt' : j < (entries inc.log).length :=
            lt_of_snoc2 hj (fun h => by cases h) (fun h => by
              injection h with hz _; subst hz
              rw [TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet (hq := hqr)] at hss'
              cases hss')
          rw [getElem?_snoc2_lt hjlt'] at hj
          rw [take_snoc2_of_le (Nat.le_of_lt hjlt')] at hss'
          exact hso j hjlt' hji z mz hj hss' y hy (fun l0 hl1 hl2 => by
            have := hall l0 hl1 hl2
            rwa [take_snoc2_of_le (by omega)] at this)
        · have hlt_i : i < (entries inc.log).length :=
            lt_of_snoc2 hi (fun h => by cases h) (fun h => by
              injection h with hz _; subst hz
              rw [TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet (hq := hqr)] at hss
              cases hss)
          rw [getElem?_snoc2_lt hlt_i] at hi
          rw [take_snoc2_of_le (Nat.le_of_lt hlt_i)] at hss
          have hso0 : sentOnce inc.agreed (entries inc.log) i s := by
            intro j hjlt hji z mz hj hss' y0 hy0 hall
            exact hso j (by simp; omega) hji z mz (by rw [getElem?_snoc2_lt hjlt]; exact hj)
              (by rw [take_snoc2_of_le (Nat.le_of_lt hjlt)]; exact hss') y0 hy0 (fun l0 hl1 hl2 => by
                rw [take_snoc2_of_le (by omega)]; exact hall l0 hl1 hl2)
          rcases hk2 hoff hfa i s n hlt_i hi hss hso0 y hy1 hy2 hocc with
            ⟨k, t1, r, hik, hkl, hk⟩ | ⟨k, e0, hik, hkl, hk, hmatch_e⟩
          · exact Or.inl ⟨k, t1, r, hik, by simp; omega, by rw [getElem?_snoc2_lt hkl]; exact hk⟩
          · refine Or.inr ⟨k, e0, hik, by simp; omega, by rw [getElem?_snoc2_lt hkl]; exact hk, ?_⟩
            cases e0 with
            | sent z mz =>
              rw [take_snoc2_of_le (Nat.le_of_lt hkl)]; exact hmatch_e
            | _ => exact hmatch_e
      sent_before := fun _ y hy1 hy2 => by
        rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.sentBefore_snoc_quiet (hq := hqr),
          sentBefore_snoc_nonProcess _ _ _ _ hne]
        exact hm.sent_before hft y hy1 hy2
      written_eq := fun _ => by
        rw [hent2, hstrq.2.1, hstrq.2.2.1, hstr.2.1, hstr.2.2.1]
        exact hm.written_eq hft
      send_buf_bytes := fun _ => by
        rw [hent2, hstrq.1, hstr.1]
        exact hm.send_buf_bytes hft
      recv_buf_bytes := fun _ _ => by
        obtain ⟨rs, hrs, -⟩ := hm.rcv_sync hft hne_ss
        dsimp only
        rw [hent2, hproto2, hstrq.2.2.2, hstr.2.2.2,
          TcpLayerTopHandshakeSynRecvRstObs.rcvdData_snoc_quiet,
          TcpLayerTopHandshakeSynRecvRstObs.peerOctets_snoc_quiet (a := inc.agreed)
            (p := inc.proto ++ [Event.received x]) (x := tx) hrs1,
          TcpLayerTopHandshakeSynRecvRstObs.acceptedBytes_snoc_quiet,
          rcvdData_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
          peerOctets_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
          acceptedBytes_snoc_nonProcess _ _ _ hne]
        exact hm.recv_buf_bytes hft hne_ss
      recv_early_bytes := fun _ _ => by
        obtain ⟨rs, hrs, -⟩ := hm.rcv_sync hft hne_ss
        dsimp only
        rw [hproto2,
          TcpLayerTopHandshakeSynRecvRstObs.recvOctets_snoc_quiet (a := inc.agreed)
            (p := inc.proto ++ [Event.received x]) (x := tx) hrs1,
          TcpLayerTopHandshakeSynRecvRstObs.acceptedBytes_snoc_quiet,
          recvOctets_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
          acceptedBytes_snoc_nonProcess _ _ _ hne]
        exact hm.recv_early_bytes hft hne_ss }

#print axioms rowMatchesInc_connRst_synRecv

end TcpLayerTopHandshakeSynRecvRstMatch
