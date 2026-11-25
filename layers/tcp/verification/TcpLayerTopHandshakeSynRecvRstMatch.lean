import TcpLayerTopHandshakeConnRstStep
import TcpLayerTopHandshakeSynRecvRstObsEnd
import TcpLayerTopHandshakeSynRecvRstRx
import TcpLayerTopHandshakeSynRecvRstTrace
import TcpLayerTopCloseArriveOpenFinRfc
import TcpLayerTopFrame
import TcpLayerTopFrameTx

/-! # A SYN-RECEIVED row against its log after a bad ACK and its reset

RFC 9293 §3.10.7.4, fifth check, SYN-RECEIVED STATE: "If the segment
acknowledgment is not acceptable, form a reset segment
<SEQ=SEG.ACK><CTL=RST> and send it." The Rust leaves the row as it was but
for `owes` (which `RowMatchesInc` does not read); the record's log gains the
arrival (`RxAction.replyRst`) and the reset
(`TcpLayerTopHandshakeSynRecvRstRfc.replyRstTx`).

`rowMatchesInc_connRst_synRecv`: the row still matches the record's log
after both (`TcpLayerTopHandshakeConnRstStep.rstInc`), on the call log with
`CallsEv.connRstOwe`. Through the frame (`TcpLayerTopFrame`): the row is
unchanged, the arrival is of class `RxQuiet` and the reset of class
`TxQuiet`, so every field is carried but the ten that read what the two
events move: the owed replies (the reset owed by the arrival is the one
sent, `TcpLayerTopHandshakeSynRecvRstTrace.connRst_after`), the endpoint
obligations (`hno'`), the timestamp state and the ECE flag (`hts_sync'`,
`hece_sync'`, as `TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel`
takes them), the ACK allowance, the congestion and Karn facts, and the
LISTEN facts.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept TcpLayerTopDataTake
open TcpLayerTopDataUserHelpers TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcHostRx TcpLayerTopDataRelOnTime TcpLayerTopDataAlign
open TcpLayerTopDataArriveRfcCore
open TcpLayerTopFrame (Fld Obs Part RxQuiet TxQuiet appendOwn_agreed appendOwn_start)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstMatch

open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)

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
  have hinc : TcpLayerTopHandshakeConnRstStep.rstInc inc x m tx more =
      TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)] := by
    simp [TcpLayerTopHandshakeConnRstStep.rstInc, TcpLayerTopRecoverable.extendLast,
      TcpLayerTopFrame.Inc.appendOwn, List.append_assoc]
  rw [hinc] at hno' ⊢
  have hqr : QuietRst tx := quietRst_replyRst net x.seg t stamp hold
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne_ss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h; cases h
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
  -- The arrival and the reset are of the frame's event classes.
  have hrx : RxQuiet inc.agreed inc.proto x := ⟨Or.inr (Or.inr hact), hq, hrn, hnc⟩
  have htx : TxQuiet inc.agreed (inc.proto ++ [.received x]) tx :=
    ⟨hqr, hheld, hnar1, hafter.2.2.2.1⟩
  have hev : ∀ h0 ∈ toHostLog [(CallsEv.connRstOwe t nm inc.pair x m tx more : CallsEv Msg)],
      TcpLayerTopFrame.NonOpenOf nm h0 := by
    intro h0 hh0
    rw [TcpLayerTopHandshakeConnRstHost.toHostLog_connRst, List.mem_cons, List.mem_singleton] at hh0
    rcases hh0 with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hk := TcpLayerTopFrame.rxTx_kept (nm := nm) (l := l) (mx := m) (mt := more) hrx htx hev
  -- The log after both, for the fields the two events move.
  have hp2 : (TcpLayerTopFrame.Inc.appendOwn inc
      [.entry (.received x m), .entry (.sent tx more)]).proto =
      (inc.proto ++ [.received x]) ++ [.sent tx] := by
    rw [TcpLayerTopFrame.appendOwn_proto, List.append_assoc]; rfl
  have he2 : entries (TcpLayerTopFrame.Inc.appendOwn inc
      [.entry (.received x m), .entry (.sent tx more)]).log =
      (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [TcpLayerTopFrame.appendOwn_entries, List.append_assoc]; rfl
  have hcong := cong_observers_snoc_nonProcess inc.agreed (entries inc.log) x m hne
  have hcongq := TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
  have hecn := ecn_observers_snoc_nonProcess inc.agreed inc.proto x hne hnc
  have hecnq := TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet (a := inc.agreed)
    (p := inc.proto ++ [Event.received x]) (x := tx) (hq := hqr)
  refine TcpLayerTopFrame.rowMatchesInc_frame hm ⟨hflt_row.1, hflt_row.2.1, hflt_row.2.2⟩ []
    (fun p _ => Part.same_refl p row) _ hk ?_
  frame_rest
  case no_owed_rst =>
    intro o h
    rw [appendOwn_agreed, hp2, hafter.1] at h
    exact hm.no_owed_rst o h
  case no_pending_obl => exact hno'
  case owed_sync =>
    intro _ r hr
    rw [appendOwn_agreed, hp2, hafter.1] at hr
    exact hm.owed_sync hft r hr
  case listen_sync =>
    intro h
    rw [hst] at h
    cases h
  case syn_recv_listen_carried =>
    dsimp only [Fld.holds, appendOwn_agreed, appendOwn_start]
    intro hsr hop hftw
    have hph1 : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
      rw [entries_snoc_entry, proj_snoc_received, phase_snoc_nonProcess _ _ _ hne]
      show phase inc.agreed inc.proto ≠ .start
      rw [hm.phase_eq]; unfold rowPhase; rw [hst]; simp
    have hph2 : phase inc.agreed (proj (entries ((inc.log ++ [.entry (.received x m)]) ++
        [.entry (.sent tx more)]))) ≠ .start := by
      rw [entries_snoc_entry, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
        TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet (hq := hqr)]
      exact hph1
    have hlc : listenCarried inc.agreed (TcpLayerTopFrame.Inc.appendOwn inc
        [.entry (.received x m), .entry (.sent tx more)]).log = listenCarried inc.agreed inc.log := by
      rw [TcpLayerTopFrame.appendOwn_log, show inc.log ++ [Ev.entry (Entry.received x m),
          Ev.entry (Entry.sent tx more)] = (inc.log ++ [.entry (.received x m)]) ++
          [.entry (.sent tx more)] by simp,
        listenCarried_snoc_nonSetting hph2 (fun _ _ h => by cases h),
        listenCarried_snoc_nonSetting hph1 (fun _ _ h => by cases h)]
    have hawait := hk .awaits (by simp)
    simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf] at hawait
    rw [hlc, hawait]
    exact hm.syn_recv_listen_carried hsr hop hftw
  case cong_sync =>
    intro _ hest
    rw [appendOwn_agreed, hp2, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet (hq := hqr),
      established_snoc_nonProcess _ _ _ hne, hest0] at hest
    cases hest
  case ts_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hs
    obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hm.ts_sync hft hs
    rw [hp2]
    simp only [TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (hq := hqr), bytesSent_snoc_rx]
    refine ⟨fun hne' => ?_, p2, p3, p4, p5, p6, fun tc htc => ?_⟩
    · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr), Option.isSome_map]
      exact tsState_isSome_snoc_nonProcess _ _ _ hne (p1 hne')
    · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr)] at htc
      obtain ⟨tc1, htc1, rfl⟩ := Option.map_eq_some_iff.mp htc
      exact hts_sync' hs tc1 htc1
  case ecn_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _
    obtain ⟨he1, he2, he3, -, he5, he6, he7, he8, he9⟩ := hm.ecn_sync hft
    rw [hp2, he2, hecnq.1, hecnq.2.1, hecnq.2.2.1, hecnq.2.2.2.1, hecnq.2.2.2.2,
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
  case ack_allowance_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ _
    have halw : ackAllowance inc.agreed (inc.proto ++ [.received x]) =
        if (ackAllowance inc.agreed inc.proto).2 then (1, false)
        else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
      unfold ackAllowance
      rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    rw [hp2, TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet (hq := hqr), halw]
    have hle0 := (hm.ack_allowance_sync hft hne_ss).1
    split_ifs with hb
    · have hz := (hm.ack_allowance_sync hft hne_ss).2.1 hb
      rw [hz]; exact ⟨by decide, (fun h => by cases h), fun _ => Or.inl (by decide)⟩
    · exact ⟨by omega, (fun h => by cases h), fun _ => Or.inl (by omega)⟩
  case karn_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _
    obtain ⟨hk1, hk2⟩ := hm.karn_sync hft
    rw [he2]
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

#print axioms rowMatchesInc_connRst_synRecv

end TcpLayerTopHandshakeSynRecvRstMatch
