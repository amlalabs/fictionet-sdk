import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # TcpLayerTopDataArriveRfcCore: RowMatchesInc kept by a non-process open-row arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopDataUserHelpers TcpLayerTopDataRfc TcpLayerTopDataRfcRx
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)
open TcpLayerTopFrame (Fld Obs Part RxQuiet appendOwn_agreed appendOwn_start)

/-! ## `RowMatchesInc` preservation for non-process open-row arrivals

Through the frame (`TcpLayerTopFrame.rowMatchesInc_frame`): the arrival is of class `RxQuiet`
(`rxQuiet_kept`), a non-OPEN event of the record (`hostQuiet_kept`), and the row writes only
`quietRxParts`. The fields it leaves are carried by the frame; the rest are proved here. -/

/-- The row parts a non-process arrival on an open row writes: the owed ACK, the Timestamps
echo and the ECN echo. -/
def quietRxParts : List Part := [.sendNext, .ackOwed, .tsRecent, .lastAckSent, .ecnState, .recvColdInvalidAck]

theorem rowMatchesInc_snoc_nonProcess_open {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hft : HasFourTuple row.state)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hact : IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648)
    (hflt_row : TcpLayerTopFrame.RowBounds row)
    (hrwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hrn : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (reply : (row'.send.next = row.send.next ∧ (x.d.action = .replyAck →
      passiveSynRetry inc.agreed inc.proto x = false ∧ row'.ack_owed = true ∧ row.state ≠ .SynSent)) ∨
      row.send.una = row.send.iss ∧ Fld.owed_sync.holds deviceMtu lwB lwE l nm row' (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m)]))
    (hrow : ∀ p, p ∉ quietRxParts → p.Same row row')
    (hecn_kept : row'.ecn.cwr_owed = row.ecn.cwr_owed ∧
      row'.ecn.reduced_until = row.ecn.reduced_until ∧ row'.ecn.timer_hold = row.ecn.timer_hold ∧
      row'.ecn.hold_end = row.ecn.hold_end)
    (hts_sync' : row'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : row'.agreed.ecn = .On ∨ row'.state = .SynSent →
      (eceOn (inc.proto ++ [.received x]) = true ↔ row'.ecn.ece_owed = true))
    (hinv_sync' : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
      | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t) :
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    RowMatchesInc deviceMtu lwB lwE (l ++ [ev]) nm row' inc' := by
  intro ev inc'
  have hne := isNonProcessReply_ne_process hact
  have hx : RxQuiet inc.agreed inc.proto x :=
    ⟨by rcases hact with h | h; exacts [Or.inl h, Or.inr (Or.inl h)], hq, hrn, hnc⟩
  have same (p : Part) (hp : p ∉ quietRxParts := by decide) : p.Same row row' := hrow p hp
  have hstate : row'.state = row.state := same .state
  have hft' : HasFourTuple row'.state := hstate ▸ hft
  have answered : x.replyWithheld = false := by
    simp [Rx.replyWithheld, zeroWindowEmptyAck, hne]
  have hnot_lis : row.state ≠ .Listen := fun h => by rw [h] at hft; exact False.elim hft
  -- A field that reads only parts the arrival keeps holds for `row'` against the old logs.
  have rf (f : Fld) (hf : ∀ p ∈ f.rowReads, p ∉ quietRxParts := by decide) :
      f.holds deviceMtu lwB lwE l nm row' inc :=
    f.row_frame (fun p hp => hrow p (hf p hp)) (TcpLayerTopFrame.rowMatchesInc_field hm f)
  have hp1 : (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m)]).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopFrame.appendOwn_proto]; rfl
  have hent1 : entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m)]).log =
      entries inc.log ++ [.received x m] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hlog1 : (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m)]).log =
      inc.log ++ [.entry (.received x m)] := TcpLayerTopFrame.appendOwn_log _ _
  have hawait : awaitsAt nm (toHostLog (l ++ [ev])) = awaitsAt nm (toHostLog l) := by
    simp only [toHostLog_append, ev, toHostLog]
    exact awaitsAt_snoc_nonOpen nm nm (toHostLog l) _ rfl
  have hev : ∀ h0 ∈ toHostLog [ev], TcpLayerTopFrame.NonOpenOf nm h0 := by
    intro h0 hh0
    simp only [ev, toHostLog, List.mem_singleton] at hh0
    exact ⟨_, hh0, rfl⟩
  let keptL : List Obs := Obs.names :: Obs.awaits :: TcpLayerTopFrame.rxKept
  have hlog : ∀ o ∈ keptL, o.Kept deviceMtu nm l inc (l ++ [ev]) [.entry (.received x m)] := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact TcpLayerTopFrame.hostQuiet_kept hev _ (by simp)
    rcases List.mem_cons.mp ho with rfl | ho
    · exact TcpLayerTopFrame.hostQuiet_kept hev _ (by simp)
    exact TcpLayerTopFrame.rxQuiet_kept hx o ho
  have hcong_obs := cong_observers_snoc_nonProcess inc.agreed (entries inc.log) x m hne
  have hecn_obs := ecn_observers_snoc_nonProcess inc.agreed inc.proto x hne hnc
  refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hm (fun _ => hflt_row) quietRxParts hrow
    keptL hlog ?_
  frame_rest
  case no_owed_rst =>
    dsimp only [Fld.holds]
    rw [hp1]; exact no_owed_rst_snoc_nonProcessReply _ _ _ hact hm.no_owed_rst
  case no_pending_obl =>
    dsimp only [Fld.holds, appendOwn_agreed, appendOwn_start]
    rw [hent1]
    exact (noPendingEndpointObligations_snoc_nonProcessReply _ _ _ _ _ _ hact hflt hm.no_pending_obl).cookie_eq
      (by simp [TcpLayerTopFrame.Inc.appendOwn, List.any_append, Ev.isRebuilt])
  case listen_sync =>
    intro hs; exact absurd (hstate ▸ hs) hnot_lis
  case syn_recv_listen_carried =>
    dsimp only [Fld.holds, appendOwn_agreed, appendOwn_start]
    intro hsr hop
    have hsr0 : row.state = .SynReceived := hstate ▸ hsr
    have hph_snoc : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
      rw [entries_snoc_entry, proj_snoc_received, phase_snoc_nonProcess _ _ _ hne]
      show phase inc.agreed inc.proto ≠ .start
      rw [hm.phase_eq]; unfold rowPhase; rw [hsr0]; dsimp only; decide
    have hlc : listenCarried inc.agreed (inc.log ++ [.entry (.received x m)]) =
        listenCarried inc.agreed inc.log :=
      listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by cases h)
    rw [hlog1, hlc, hawait]
    exact (rf .syn_recv_listen_carried) hsr hop
  case ts_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hs
    obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hm.ts_sync hft (by rw [← same .agreed]; exact hs)
    obtain ⟨st1, st2⟩ := same .sendColdTs
    rw [hp1, st1, st2]
    refine ⟨fun hne_ss => tsState_isSome_snoc_nonProcess _ _ _ hne (p1 (hstate ▸ hne_ss)),
      p2, Nat.le_trans p3 (same .now),
      fun t0 => by simp only [bytesSent_snoc_rx]; exact p4 t0,
      by simp only [bytesSent_snoc_rx]; exact p5,
      fun t0 ht0 => by simp only [bytesSent_snoc_rx]; exact p6 t0 ht0,
      hts_sync' hs⟩
  case cubic_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ notTimeWait active
    have noAdvance : acksNew inc.agreed inc.proto x = false := by
      unfold acksNew
      rw [sndState_snoc_nonProcess _ _ _ hne, TcpProtoSpec.SendStream.lt32_self]
    rw [hp1, appendOwn_agreed, established_snoc_nonProcess _ _ _ hne, hent1,
      cubicCaBounds_snoc_no_new_ack _ _ _ _ noAdvance]
    exact (rf .cubic_sync) hft' notTimeWait active
  case cong_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hest
    have hest0 : established inc.agreed inc.proto = true := by
      rw [hp1, established_snoc_nonProcess _ _ _ hne] at hest; exact hest
    have previous := (rf .cong_sync) hft' hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
    dsimp only [appendOwn_agreed]
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩ := previous
    have hrep : rowRepairHistory row' (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m)]) :=
      rowRepairHistory_append [.received x m] hc14 hent1 rfl
        (le_refl _) (le_refl _) (Or.inl rfl) (le_refl _) (le_refl _) id
        (fun j x' m' hj => by
          match j with
          | 0 =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            rw [Nat.add_zero, List.take_left' rfl]
            unfold repairs acksNew
            rw [sndState_snoc_nonProcess _ _ _ hne, TcpProtoSpec.SendStream.lt32_self]
            split <;> simp
          | _ + 1 => simp at hj)
        (fun j t' cv' pc' hj => by
          match j with
          | 0 => simp at hj
          | _ + 1 => simp at hj)
    rw [hent1, hp1, hcong_obs.1, hcong_obs.2.1, hcong_obs.2.2.1, hcong_obs.2.2.2.1,
        rtoRecoveryPoint_snoc_nonProcess _ _ _ _ hne, rxs_process_ack_snoc_nonProcess _ _ hne]
    refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, hc9, hc10, hc11, hc12,
      fun i s n hilt hi hss y hy1 hy2 hocc hstay => ?_, hrep⟩
    · intro ep hep
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hc8 ep hep
      exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.received x m])
        (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
        e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
    · have hlt_tr : i < (entries inc.log).length :=
        (lt_length_of_getElem?_snoc_ne hi (fun heq => by cases heq)).1
      rw [getElem?_snoc_lt hlt_tr] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlt_tr)] at hss
      set tr : List (Entry Msg) := entries inc.log
      set e_rx : Entry Msg := Entry.received x m
      have hsum_gen : ∀ (f g : Nat → Nat),
          f tr.length = 0 →
          (∀ k < tr.length, f k = g k) →
          (((List.range (tr ++ [e_rx]).length).filter
              (fun k => decide (i < k ∧ k ≤ (tr ++ [e_rx]).length - 1))).map f).sum =
          (((List.range tr.length).filter
              (fun k => decide (i < k ∧ k ≤ tr.length - 1))).map g).sum := by
        intro f g hf_end hfg
        have hlen_eq : (tr ++ [e_rx]).length = tr.length + 1 := by simp
        rw [hlen_eq, List.range_succ, List.filter_append, List.map_append, List.sum_append]
        have htail : (([tr.length].filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1))).map f).sum = 0 := by
          simp only [List.filter_cons, List.filter_nil]
          split <;> simp [hf_end]
        rw [htail, Nat.add_zero]
        have hfilt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr
          intro k hk; simp only [List.mem_range] at hk
          simp only [decide_eq_decide]; omega
        rw [hfilt]
        congr 1
        apply List.map_congr_left
        intro k hk
        exact hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
      have hmax_eq : maxSmssInRange (tr ++ [e_rx]) i ((tr ++ [e_rx]).length - 1) =
          maxSmssInRange tr i (tr.length - 1) := by
        unfold maxSmssInRange
        have hlen_eq : (tr ++ [e_rx]).length = tr.length + 1 := by simp
        rw [hlen_eq, List.range_succ, List.filter_append, List.filterMap_append]
        have htr_at : (tr ++ [e_rx])[tr.length]? = some e_rx := by simp
        have htail_len : (List.filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) [tr.length]) =
            if decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) then [tr.length] else [] := by
          simp only [List.filter_cons, List.filter_nil]
        rw [htail_len]
        have hf_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; simp only [List.mem_range] at hk
          simp only [decide_eq_decide]; omega
        split
        · simp only [List.filterMap_cons, List.filterMap_nil, htr_at, e_rx, List.append_nil]
          rw [hf_eq]
          congr 1
          apply List.filterMap_congr
          intro k hk
          rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]
        · simp only [List.filterMap_nil, List.append_nil]
          rw [hf_eq]
          congr 1
          apply List.filterMap_congr
          intro k hk
          rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]
      obtain ⟨hca1, hca2⟩ := hc13 i s n hlt_tr hi hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · exact Eq.trans (hsum_gen _ _ (by simp [e_rx])
          (fun k hk => by rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]; rfl)) (hca1 h1)
      · rw [hmax_eq]
        exact Nat.le_trans (Nat.le_of_eq (hsum_gen _ _ (by simp [e_rx])
          (fun k hk => by rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]; rfl))) (hca2 h2)
  case ecn_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _
    obtain ⟨he1, he2, he3, -, he5, he6, he7, he9, he10⟩ := hm.ecn_sync hft
    obtain ⟨ecw, ered, ehold, eend⟩ := hecn_kept
    have e_una : row'.send.una = row.send.una := same .sendUna
    have e_max : row'.send.max = row.send.max := same .sendMax
    have e_iss : row'.send.iss = row.send.iss := same .sendIss
    have e_fin : row'.send.fin = row.send.fin := same .sendFin
    rw [hp1, hent1, hecn_obs.1, hecn_obs.2.2.2,
        hcong_obs.2.2.2.2.2, same .agreed, ecw, ered, ehold, eend, e_una, e_iss,
        TcpLayerTier1.eceDataEnd_congr e_fin e_max,
        TcpLayerTier1.ecnReductionCeiling_congr e_iss e_max,
        same .timersRetransmit, hstate, peerSyn_snoc_nonProcess _ _ hne]
    refine ⟨he1, fun may => he2 (hecn_obs.2.1 may), fun must => he3 (hecn_obs.2.2.1 must),
      fun on => hece_sync' (by rw [same .agreed, hstate]; exact on), he5, he6, he7, ?_,
      TcpLayerTopInv.reductionWindow_keep he10
        (by unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl)
        (stream_calls_snoc_rx inc.agreed (entries inc.log) x m).2.2.1
        (ackedStreamOffset_snoc_nonProcess _ _ _ hne) rfl rfl rfl rfl id rfl⟩
    intro hntw i x0 m0 hi hpr hece hmay hred c hc hcw hnote
    have hlti : i < (entries inc.log).length := by
      by_contra hge
      have hlen : i < (entries inc.log ++ [Entry.received x m]).length := by
        by_contra hge'
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge')] at hi; cases hi
      have heq : i = (entries inc.log).length := by simp at hlen; omega
      subst heq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hi
      injection hi with hx_eq _
      subst hx_eq; exact hne hpr
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hmay hred hc
    rw [rtoAtReaction_snoc_nonReact _ _ _ _ i hlti rfl]
    exact he9 hntw i x0 m0 hi hpr hece hmay hred c hc hcw
      (fun j hij hjlt e' hj => hnote j hij (by simp; omega) e' (by rw [getElem?_snoc_lt hjlt]; exact hj))
  case owed_sync =>
    obtain ⟨cursor, ordinary⟩ | ⟨-, tracked⟩ := reply
    · dsimp only [Fld.holds, appendOwn_agreed]
      intro _ r hr
      have hrN : row'.recv.next = row.recv.next := same .recvNext
      have hrE : row'.recv.edge = row.recv.edge := same .recvEdge
      have hsendA' (hsendA : row.send.next = row.send.max ∧ row.send.una = row.send.max ∧
          row.incarnation.resend = conn.Resend.No ∧ row.send.iss.val < row.send.una.val) :
          row'.send.next = row'.send.max ∧ row'.send.una = row'.send.max ∧
            row'.incarnation.resend = conn.Resend.No ∧ row'.send.iss.val < row'.send.una.val := by
        rw [cursor, same .sendMax, same .sendUna, same .resend, same .sendIss]; exact hsendA
      have hsyn' (hn : row.send.next = row.send.iss) : row'.send.next = row'.send.iss := by
        rw [cursor, same .sendIss]; exact hn
      have kept : Fld.owed_sync.holds deviceMtu lwB lwE l nm row' inc := by
        intro _ q member
        rcases hm.owed_sync hft q member with ⟨n, rfl, ha, window⟩ | ⟨rfl, ha, send⟩ | ⟨rfl, syn⟩
        · exact .inl ⟨n, rfl, hack_mono ha, by rw [hrN, hrE]; exact window⟩
        · exact .inr (.inl ⟨rfl, hack_mono ha, hsendA' send⟩)
        · exact .inr (.inr ⟨rfl, hsyn' syn⟩)
      rw [hp1] at hr
      rcases hact with hrep | hdrop
      · rw [owedReplies_snoc_ordinaryAck _ _ _ hrep (ordinary hrep).1, List.mem_append, List.mem_singleton] at hr
        rcases hr with previous | rfl
        · exact kept hft' _ previous
        · obtain ⟨ha', hne_ss0⟩ := (ordinary hrep).2
          obtain ⟨rs, hrs, hnext, -⟩ := hm.rcv_sync hft hne_ss0
          have hrn_eq := hrn rs hrs
          exact .inl ⟨x.d.rcvNxt, rfl, ha', by rw [hrn_eq, hnext, hrN]; simp [le32],
            by rw [hrn_eq, hnext, hrN, hrE]; exact TcpLayerTopInv.owedWindow_self _ _ hrwin⟩
      · rw [owedReplies_snoc_dropSilent _ _ _ hdrop] at hr
        exact kept hft' _ hr
    · exact tracked
  case ack_owed_read =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ _ _ h0
    rw [hp1] at h0
    have := ackAllowance_snoc_received_pos inc.agreed inc.proto x answered
    omega
  case ack_allowance_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hne_ss
    have hne_ss0 : row.state ≠ .SynSent := hstate ▸ hne_ss
    have halw : ackAllowance inc.agreed (inc.proto ++ [.received x]) =
        if (ackAllowance inc.agreed inc.proto).2 then (1, false)
        else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
      unfold ackAllowance
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [answered, Bool.false_eq_true, ↓reduceIte]
    rw [hp1, halw, same .recvUnack]
    have hle0 := (hm.ack_allowance_sync hft hne_ss0).1
    split_ifs with hb
    · have hz := (hm.ack_allowance_sync hft hne_ss0).2.1 hb
      rw [hz]; exact ⟨by decide, (fun h => by cases h), fun _ => Or.inl (by decide)⟩
    · exact ⟨by omega, (fun h => by cases h), fun _ => Or.inl (by omega)⟩
  case invalid_ack_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _
    rw [hp1]
    exact hinv_sync'
  case window_probe_sync =>
    have probing : TcpEffect.probing row' = TcpEffect.probing row := by
      obtain ⟨cursor, -⟩ | ⟨unacked, -⟩ := reply
      · exact TcpEffect.probing_congr (same .sendWindow) (same .sendMax) (same .sendUna) (same .sendIss) cursor
          (same .sendFin) (same .sendBuffer)
      · have before := (congrArg UScalar.val unacked).le
        rw [TcpEffect.probing_of_una_le_iss before,
          TcpEffect.probing_of_una_le_iss (by rw [same .sendUna, same .sendIss]; exact before)]
    exact TcpLayerTopFrame.rxQuiet_kept (l := l) hx .windowProbes (by decide) _ _ _ _ _ _ _ _ row'
      (hm.window_probe_sync.row_frame (fun four up => ⟨hstate ▸ four, hstate ▸ up⟩) (same .probes).1 probing (same .probes).2)

#print axioms rowMatchesInc_snoc_nonProcess_open

end TcpLayerTopDataArriveRfcCore
