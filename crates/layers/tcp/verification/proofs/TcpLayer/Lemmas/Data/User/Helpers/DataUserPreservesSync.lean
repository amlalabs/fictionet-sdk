import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataRfc

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserHelpers

theorem dataUser_preserves_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {last : Inc Msg}
    {e : Entry Msg} (he : IsDataUserEntry e)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row last)
    (hst : row'.state = row.state) (hends : row'.ends = row.ends)
    (hag : row'.agreed = row.agreed) (hcong : row'.congestion = row.congestion)
    (hsettings : row'.settings = row.settings) (hecn : row'.ecn = row.ecn)
    (hkarn : row'.karn = row.karn) (htim : row'.timers = { row.timers with idle := row'.timers.idle, wake := row'.timers.wake })
    (huna : row'.send.una = row.send.una) (hmax : row'.send.max = row.send.max)
    (hiss : row'.send.iss = row.send.iss)
    (hfin : row'.send.fin = row.send.fin)
    (hnag : row'.nagle = row.nagle) (_hret : row'.retrans = row.retrans)
    (hut : row'.user_timeout_ms = row.user_timeout_ms) (hka : row'.keep_alive_ms = row.keep_alive_ms)
    (_hrep : row'.reports = row.reports) (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit) (hop : row'.opened = row.opened)
    (hloss_fl : row'.send_cold.loss_flight = row.send_cold.loss_flight)
    (hep_bud : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (hep_sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (hep_last : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq)
    (hprev_st : row'.send_cold.prev_loss_start = row.send_cold.prev_loss_start)
    (hprev_end : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window) :
    let last' : Inc Msg := { last with own := last.own ++ [.entry e] }
    let tr' := entries last'.log
    (nagleOn tcpEndpointConfig tr' = (match row'.nagle with | .On => true | .Off => false) ∧
     cubicOn tr' = (match row'.settings.algorithm with | .Cubic => true | .Reno => false) ∧
     r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr') =
       (if row'.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row'.settings.r2_ms.val)) ∧
     userTimeoutNow tr' = (if row'.user_timeout_ms = seq.FAR then none else some row'.user_timeout_ms.val) ∧
     (keepAliveNow tcpEndpointConfig tr').1 = (row'.keep_alive_ms != seq.FAR) ∧
     (row'.keep_alive_ms ≠ seq.FAR → (keepAliveNow tcpEndpointConfig tr').2 = row'.keep_alive_ms.val) ∧
     reportsOn tcpEndpointConfig tr' = (match row'.settings.reports with | .On => true | .Off => false) ∧
     diffservNow tcpEndpointConfig tr' = row'.tos.val / 4 ∧
     ttlNow tcpEndpointConfig tr' = (match row'.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
     openedPassively tr' = (match row'.opened with | .Passive => true | .Active => false)) ∧
    (HasFourTuple row'.state → established last'.agreed last'.proto = true →
      (∃ c, congestionNow tr' = some c ∧
        c.cwnd = row'.congestion.cwnd.val ∧ c.ssthresh = row'.congestion.ssthresh.val ∧ c.smss = row'.congestion.mss.val) ∧
      row'.agreed.send_mss.val ≤ row'.congestion.mss.val ∧
      row'.congestion.mss.val ≤
        min last'.agreed.sendMss (TcpEffect.deviceMss row'.ends.network deviceMtu).val -
          (match row'.agreed.stamps with | .On => 12 | .Off => 0) ∧
      (row'.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks last'.agreed tr' ≥ 3) ∧
      (row'.congestion.duplicate_acks.val < 3 → row'.congestion.duplicate_acks.val = dupAcks last'.agreed tr') ∧
      (row'.congestion.recovery = .Fast ↔
        (inRecovery last'.agreed tr' = true ∨ (lossEpisode last'.agreed tr').1.isSome = true)) ∧
      (inRecovery last'.agreed tr' = true → (lossEpisode last'.agreed tr').1.isSome = true) ∧
      (∀ ep, (lossEpisode last'.agreed tr').1 = some ep →
        ep.recover = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        ep.flight = row'.send_cold.loss_flight.val ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val ∧
        row'.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
        (row'.send_cold.ep_seg_sent.val > 0 → row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast last'.agreed tr' row'.send_cold.ep_last_seq.val) ∧
        RoundSync last'.agreed tr' ep row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) ∧
      ((rtoRecoveryPoint last'.agreed tr' ≠ none →
          row'.send.una.val ≤ row'.congestion.recover.val + 1) ∧
        (∀ rp, rtoRecoveryPoint last'.agreed tr' = some rp →
          rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
          row'.congestion.recover.val + 1 ≤ row'.send.max.val)) ∧
      (row'.has_rx_ack_window = true ↔
        ((rxs last'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
      (∀ r, ((rxs last'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
        row'.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
      (match (lossEpisode last'.agreed tr').2 with
       | none => row'.send_cold.prev_loss_end = 0#u64
       | some w =>
           row'.send_cold.prev_loss_end ≠ 0#u64 ∧
           UInt32.ofNat row'.send_cold.prev_loss_start.val = w.start ∧
           UInt32.ofNat row'.send_cold.prev_loss_end.val = w.windowEnd ∧
           row'.send_cold.prev_loss_start.val < row'.send_cold.prev_loss_end.val ∧
           ((lossEpisode last'.agreed tr').1 = none →
             row'.send.una.val < row'.send_cold.prev_loss_end.val) ∧
           row'.send_cold.prev_loss_end.val - row'.send_cold.prev_loss_start.val < 2147483648 ∧
           row'.send_cold.prev_loss_start.val - row'.send.una.val < 2147483648 ∧
           row'.send_cold.prev_loss_end.val - row'.send.una.val < 2147483648) ∧
      (∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) →
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true →
          ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies s.seg (UInt32.ofNat y) = true →
            (∀ k, i < k → k ≤ tr'.length →
              outstanding (sndState last'.agreed (proj (tr'.take k))) (UInt32.ofNat y) = true) →
            let caSum := (((List.range tr'.length).filter (fun k => i < k ∧ k ≤ tr'.length - 1)).map
              fun k => match tr'[k]?, congestionNow (tr'.take k) with
                | some (.congestion _ c), some pc =>
                  if cubicOn (tr'.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                     caGrowth last'.agreed (tr'.take k) = true
                  then c.cwnd - pc.cwnd else 0
                | _, _ => 0).sum
            (row'.congestion.round_end.val ≤ y → caSum = 0) ∧
            (y < row'.congestion.round_end.val → caSum ≤ maxSmssInRange tr' i (tr'.length - 1))) ∧
      rowRepairHistory row' last') ∧
    (HasFourTuple row'.state →
      (ectEver last'.proto = true → row'.agreed.ecn = .On) ∧
      (ecnMayMark last'.proto = true → row'.agreed.ecn = .On) ∧
      (ecnRequired last'.proto = true → (peerSyn last'.proto).isSome = true → row'.agreed.ecn = .On) ∧
      (row'.agreed.ecn = .On ∨ row'.state = .SynSent →
        (eceOn last'.proto = true ↔ row'.ecn.ece_owed = true)) ∧
      (cwrPending last'.agreed last'.proto = true → row'.ecn.cwr_owed = true) ∧
      (row'.ecn.cwr_owed = true → ectEver last'.proto = true →
        cwrPending last'.agreed last'.proto = true) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        reducedThisWindow last'.agreed tr' = true) ∧
      (row'.state ≠ .TimeWait →
        ∀ i x m, tr'[i]? = some (.received x m) → x.d.action = .process →
          x.seg.header.flags.ece = true → ecnMayMark (proj (tr'.take i)) = true →
          reducedThisWindow last'.agreed (tr'.take i) = false →
          ∀ c, congestionNow (tr'.take i) = some c → c.cwnd ≤ c.smss →
          (∀ j, i < j → j < tr'.length → ∀ e', tr'[j]? = some e' →
            e'.ecnHoldExpiry? = none) →
          row'.ecn.timer_hold = true ∧
          min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto last'.agreed tr' i)
            (seq.FAR.val : Rat) ≤ (row'.timers.retransmit.val : Rat) ∧
          min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto last'.agreed tr' i)
            (seq.FAR.val : Rat) ≤ (row'.ecn.hold_end.val : Rat)) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        ∃ off, lastReductionOffset last'.agreed tr' = some off ∧
          (row'.send.una.val < row'.ecn.reduced_until.val →
            sentNew last'.agreed tr' ≤ off ∨
            ackedStreamOffset last'.agreed last'.proto +
              (row'.ecn.reduced_until.val - row'.send.una.val) ≤ off) ∧
          ((TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val →
            sentNew last'.agreed tr' ≤ off)) ∧
      row'.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row'.send ∧
      MarkerCovers (row'.agreed.ecn = .On ∨ row'.state = .SynSent) last'.agreed tr'
        (TcpLayerTier1.eceDataEnd row'.send).val row'.send.iss.val row'.ecn.reduced_until.val) ∧
    (HasFourTuple row'.state →
      (row'.karn.active = true →
        row'.send.una.val < row'.karn.seq.val ∧ row'.karn.seq.val ≤ row'.send.max.val ∧
        ∃ i s n, i < tr'.length ∧ tr'[i]? = some (.sent s n) ∧
          s.t = row'.karn.sent_at.val ∧
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true ∧
          sentOnce last'.agreed tr' i s ∧
          occupies s.seg (UInt32.ofNat (row'.karn.seq.val - 1)) = true) ∧
      (row'.agreed.stamps = .Off → row'.karn.active = false →
        ∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) →
          (last'.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true →
          sentOnce last'.agreed tr' i s →
          ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies s.seg (UInt32.ofNat y) = true →
            (∃ k t r, i < k ∧ k < tr'.length ∧ tr'[k]? = some (.rtt t r)) ∨
            (∃ k e0, i < k ∧ k < tr'.length ∧ tr'[k]? = some e0 ∧
              match e0 with
              | .lossDetected _ _ | .timerExpired _ => True
              | .sent z _ => ∃ y', retransmits last'.agreed (proj (tr'.take k)) z.seg y' = true
              | _ => False))) := by
  intro last' tr'
  set tr := entries last.log
  have hlog' : last'.log = last.log ++ [.entry e] := by unfold Conn.log; simp [last', List.append_assoc]
  have htr' : tr' = tr ++ [e] := by dsimp only [tr', tr]; rw [hlog', entries_snoc_entry]
  have hproto' : last'.proto = last.proto := by
    unfold Conn.proto; rw [hlog', entries_snoc_entry]; exact proj_snoc_dataUser _ he
  have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed last.log last.start.isReopened he
  have hex := dataUser_preserves_extra tcpEndpointConfig last.agreed tr he
  have hrto_rec : rtoRecoveryPoint last.agreed (tr ++ [e]) = rtoRecoveryPoint last.agreed tr := by
    unfold rtoRecoveryPoint; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hsentOnce_iff : ∀ i s, i < tr.length → (sentOnce last.agreed (tr ++ [e]) i s ↔ sentOnce last.agreed tr i s) := by
    intro i s hlti
    constructor
    · intro h j hltj hne z m hj hss y hocc hout
      exact h j (by simp; omega) hne z m (by rw [List.getElem?_append_left hltj]; exact hj)
        (by rw [List.take_append_of_le_length (Nat.le_of_lt hltj)]; exact hss) y hocc
        (fun l hl1 hl2 => by rw [List.take_append_of_le_length (by omega)]; exact hout l hl1 hl2)
    · intro h j hltj hne z m hj hss y hocc hout
      have hltj' : j < tr.length := by
        by_contra hge
        have heq : j = tr.length := by simp at hltj; omega
        subst heq; simp at hj; exact dataUser_ne_sent he z m hj
      rw [List.getElem?_append_left hltj'] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt hltj')] at hss
      exact h j hltj' hne z m hj hss y hocc
        (fun l hl1 hl2 => by
          have := hout l hl1 hl2
          rwa [List.take_append_of_le_length (by omega)] at this)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
    simp only [htr', hnag, hsettings, hut, hka, htos, hhop, hop]
    have htr_l : tr ++ [e] = entries (last.log ++ [.entry e]) := (entries_snoc_entry last.log e).symm
    refine ⟨by rw [htr_l, hmeta.2.1]; exact s1,
      by rw [hex.1]; exact s2,
      by rw [hex.2.1]; exact s3,
      by rw [hex.2.2.1]; exact s4,
      by rw [hex.2.2.2.1]; exact s5,
      by rw [hex.2.2.2.1]; exact s6,
      by rw [htr_l, hmeta.2.2.1]; exact s7,
      by rw [htr_l, hmeta.2.2.2.1]; exact s8,
      by rw [htr_l, hmeta.2.2.2.2.1]; exact s9,
      by rw [htr_l, hmeta.2.2.2.2.2.1]; exact s10⟩
  · intro hft hest
    have hft0 : HasFourTuple row.state := hst ▸ hft
    have hest0 : established last.agreed last.proto = true := hproto' ▸ hest
    have before := hm.cong_sync hft0 hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at before
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := before
    have hrepair : rowRepairHistory row' last' := by
      refine rowRepairHistory_append [e] c14 htr' rfl (le_of_eq (by rw [hcong]))
        (le_of_eq (by rw [hcong])) (Or.inl (by rw [hcong])) (by rw [huna]) (by rw [hmax])
        (by rw [hst]; exact id) ?_ ?_
      · intro j x m hj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          rcases he with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
        | succ j => simp at hj
      · intro j t cv pc hj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          rcases he with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
        | succ j => simp at hj
    rw [htr', hproto', show last'.agreed = last.agreed from rfl, hcong, hag, hends, huna, hmax,
        hloss_fl, hep_bud, hep_sent, hep_last, hprev_st, hprev_end, hhas_rxw, hlast_rxw]
    refine ⟨by rw [hex.2.2.2.2.1]; exact c1, c2, c3,
      by rw [hex.2.2.2.2.2.1]; exact c4,
      by rw [hex.2.2.2.2.2.1]; exact c5,
      by rw [hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1]; exact c6,
      by rw [hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1]; exact c7,
      fun ep hep => ?_,
      by rw [hrto_rec]; exact c9,
      c10, c11,
      by rw [hex.2.2.2.2.2.2.2.1]; exact c12,
      fun i s n hlti hi hss y hy1 hy2 hocc hstay => ?_, hrepair⟩
    · rw [hex.2.2.2.2.2.2.2.1] at hep
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
      exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [e])
        (fun e' he' s n => by rw [List.mem_singleton.mp he']; exact dataUser_ne_sent he s n)
        e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
    · have hlti' : i < tr.length := by
        by_contra hge
        have heq : i = tr.length := by simp at hlti; omega
        subst heq; simp at hi; exact dataUser_ne_sent he s n hi
      rw [List.getElem?_append_left hlti'] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti')] at hss
      have hca_eq :
          (((List.range (tr ++ [e]).length).filter (fun k => i < k ∧ k ≤ (tr ++ [e]).length - 1)).map
            fun k => match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn ((tr ++ [e]).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth last.agreed ((tr ++ [e]).take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0).sum =
          (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map
            fun k => match tr[k]?, congestionNow (tr.take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth last.agreed (tr.take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0).sum := by
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.range_succ,
          List.filter_append, List.map_append, List.sum_append]
        have hlast0 : (match (tr ++ [e])[tr.length]?, congestionNow ((tr ++ [e]).take tr.length) with
            | some (.congestion _ c), some pc =>
              if cubicOn ((tr ++ [e]).take tr.length) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                 caGrowth last.agreed ((tr ++ [e]).take tr.length) = true
              then c.cwnd - pc.cwnd else 0
            | _, _ => 0) = 0 := by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlast0, Nat.add_zero]
        have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt]; congr 1
        apply List.map_congr_left; intro k hk
        rw [List.mem_filter, List.mem_range] at hk
        rw [List.getElem?_append_left hk.1, List.take_append_of_le_length (Nat.le_of_lt hk.1)]
      have hmax_eq : maxSmssInRange (tr ++ [e]) i ((tr ++ [e]).length - 1) = maxSmssInRange tr i (tr.length - 1) := by
        unfold maxSmssInRange
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.range_succ,
          List.filter_append, List.filterMap_append]
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          (simp only [List.append_nil]; congr 1; rw [hflt]; apply List.filterMap_congr; intro k hk;
           rw [List.mem_filter, List.mem_range] at hk; rw [List.getElem?_append_left hk.1])
      dsimp only
      rw [hca_eq, hmax_eq]
      exact c13 i s n hlti' hi hss y hy1 hy2 hocc (stay_of_prefix ⟨[e], rfl⟩ hstay)
  · intro hft
    have hft0 : HasFourTuple row.state := hst ▸ hft
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync hft0
    rw [hproto', htr', show last'.agreed = last.agreed from rfl, hst, hag, hecn,
      TcpLayerTier1.eceDataEnd_congr hfin hmax, huna,
      TcpLayerTier1.ecnReductionCeiling_congr hiss hmax, htim]
    refine ⟨e1, e2, e3, e4, e5, e6, fun hlt => by rw [hex.2.2.2.2.2.2.2.2]; exact e7 hlt, ?_,
      TcpLayerTopInv.reductionWindow_keep e10 (lastReductionOffset_snoc_dataUser _ tr he)
        (sentNew_snoc_dataUser _ tr he) rfl rfl rfl rfl rfl id (by rw [hiss])⟩
    intro hntw i x m hi hpr hece hmay hred c hc hcw hnote
    have hlti : i < tr.length := by
      by_contra hge
      have hlen : i < (tr ++ [e]).length := by
        by_contra hge'
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge')] at hi; cases hi
      have heq : i = tr.length := by simp at hlen; omega
      subst heq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hi
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hi
    rw [List.getElem?_append_left hlti] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hmay hred hc
    have hnr : e.isReaction = false := by
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [rtoAtReaction_snoc_nonReact _ _ _ _ i hlti hnr]
    exact e9 hntw i x m hi hpr hece hmay hred c hc hcw
      (fun j hij hjlt e' hj => hnote j hij (by simp [tr]; omega) e' (by rw [List.getElem?_append_left hjlt]; exact hj))
  · intro hft
    have hft0 : HasFourTuple row.state := hst ▸ hft
    obtain ⟨k1, k2⟩ := hm.karn_sync hft0
    rw [htr', show last'.agreed = last.agreed from rfl, hkarn, huna, hmax, hag]
    have htr_def : entries last.log = tr := rfl
    refine ⟨fun hact => ?_, fun hoff hnf i s n hlti hi hck hss hso y hy1 hy2 hocc => ?_⟩
    · obtain ⟨h1, h2, i, s, n, hlti, hi, ht, hss, hso, hocc⟩ := k1 hact
      rw [htr_def] at hlti hi hss hso
      exact ⟨h1, h2, i, s, n, by simp; omega, by rw [List.getElem?_append_left hlti]; exact hi, ht,
        by rw [List.take_append_of_le_length (Nat.le_of_lt hlti)]; exact hss,
        (hsentOnce_iff i s hlti).mpr hso, hocc⟩
    · have hlti' : i < tr.length := by
        by_contra hge
        have heq : i = tr.length := by simp at hlti; omega
        subst heq; simp at hi; exact dataUser_ne_sent he s n hi
      rw [List.getElem?_append_left hlti'] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti')] at hss
      rcases k2 hoff hnf i s n hlti' hi (karnCookie_prefix hck) hss ((hsentOnce_iff i s hlti').mp hso) y hy1 hy2 hocc with
        ⟨k, t, r, hik, hltk, hk⟩ | ⟨k, ev0, hik, hltk, hk, hme⟩
      · rw [htr_def] at hltk hk
        exact Or.inl ⟨k, t, r, hik, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hk⟩
      · rw [htr_def] at hltk hk
        refine Or.inr ⟨k, ev0, hik, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hk, ?_⟩
        cases ev0 with
        | sent z m => simpa only [List.take_append_of_le_length (Nat.le_of_lt hltk)] using hme
        | _ => exact hme

end TcpLayerTopDataUserHelpers
