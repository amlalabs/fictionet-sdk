import TcpLayer.Lemmas.Data.EcnRefused
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.NonWire.ReducedThisWindowSnocCongestionOfSet
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopDataGeneralGoSameAckFields: reduction-offset, SYN and quiet-reaction observers over a same-ACK receive -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields
open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## `ecn_sync` over a same-ACK receive and its quiet reaction -/

section Spec

open TcpLayerTopFrame (Fld)

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)

open TcpLayerTopDataGeneralGoSameAckReact (QuietReact QuietEntry quietReact_react quietEntry_react
  cw_list rto_append_quiet)

open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj)

theorem quietEntry_not_received {e : Entry Msg} (h : QuietEntry e) (y : Rx) (my : RecvMore) :
    e ≠ .received y my := by
  rcases h with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> intro h <;> cases h

/-- An urgent report leaves the last reduction. -/
theorem lastReductionOffset_snoc_urgent (a : Agreed) (tr : List (Entry Msg)) (t n : Nat) :
    lastReductionOffset a (tr ++ [.report t (.urgent n)]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  rfl

/-- An urgent report leaves the window's reduction. -/
theorem reducedThisWindow_snoc_urgent (a : Agreed) (tr : List (Entry Msg)) (t n : Nat) :
    reducedThisWindow a (tr ++ [.report t (.urgent n)]) = reducedThisWindow a tr := by
  have hsn : sentNew a (tr ++ [.report t (.urgent n)]) = sentNew a tr :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a _ _ (by intro s m h; cases h)
  have hproj : proj (tr ++ [Entry.report (Message := Msg) t (.urgent n)]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_urgent, hsn, hproj]

theorem lastReductionOffset_snoc_cut (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (he : ((∃ t, e = .wire (.cwndReduced t)) ∧ congestionSignal a tr = true) ∨
      (∃ t y, e = .lossDetected t y)) :
    lastReductionOffset a (tr ++ [e]) = some (sentNew a tr) := by
  unfold lastReductionOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  rcases he with ⟨⟨t, rfl⟩, hs⟩ | ⟨t, y, rfl⟩
  · simp [hs]
  · rfl

/-- A `cwndReduced` that answers no congestion signal leaves the last reduction. -/
theorem lastReductionOffset_snoc_cwndReduced_quiet (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (hs : congestionSignal a tr = false) :
    lastReductionOffset a (tr ++ [.wire (.cwndReduced t)]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, hs, Bool.false_eq_true, ↓reduceIte]

/-- After `cwndReduced` or a loss detection the window counts as reduced. -/
theorem reducedThisWindow_snoc_cut (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (he : ((∃ t, e = .wire (.cwndReduced t)) ∧ congestionSignal a tr = true) ∨
      (∃ t y, e = .lossDetected t y)) :
    reducedThisWindow a (tr ++ [e]) = true := by
  have hsn : sentNew a (tr ++ [e]) = sentNew a tr :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a tr e
      (by rcases he with ⟨⟨t, rfl⟩, -⟩ | ⟨t, y, rfl⟩ <;> intro s m h <;> cases h)
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_cut a tr e he, hsn]
  simp

/-- A congestion record keeps a reduced window reduced. -/
theorem reducedThisWindow_snoc_congestion_true (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (cv : CongestionVars) (h : reducedThisWindow a tr = true) :
    reducedThisWindow a (tr ++ [.congestion t cv]) = true := by
  obtain ⟨-, -, hlro⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs a tr t cv
  have key : ∀ (b : Bool) (s : Nat) (L : Option Nat),
      ((if b = true then some s else L) = some s) ∨ ((if b = true then some s else L) = L) := by
    intro b s L; cases b <;> simp
  have hor : lastReductionOffset a (tr ++ [.congestion t cv]) = some (sentNew a tr) ∨
      lastReductionOffset a (tr ++ [.congestion t cv]) = lastReductionOffset a tr := by
    rw [hlro]
    cases congestionNow tr with
    | none => exact Or.inr rfl
    | some pc => dsimp only; exact key _ _ _
  rcases hor with hset | hun
  · exact TcpLayerTopDataProcBurstObs.reducedThisWindow_snoc_congestion_of_set a tr t cv hset
  · rw [TcpLayerTopDataProcBurstObs.reducedThisWindow_snoc_congestion_of_unchanged a tr t cv hun]
    exact h

/-- Quiet entries keep a reduced window reduced. -/
theorem reducedThisWindow_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, QuietEntry e) (h : reducedThisWindow a tr = true) :
    reducedThisWindow a (tr ++ es) = true := by
  induction es using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w e ih =>
    rw [← List.append_assoc]
    have ih' := ih (fun e' he' => hes e' (List.mem_append_left _ he'))
    rcases hes e (List.mem_append_right _ (List.mem_singleton_self _)) with
      (⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩) | ⟨t, n, rfl⟩
    · exact reducedThisWindow_snoc_congestion_true a _ t cv ih'
    · cases hs : congestionSignal a (tr ++ w)
      · have hsn : sentNew a ((tr ++ w) ++ [.wire (.cwndReduced t)]) = sentNew a (tr ++ w) :=
          TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a _ _ (by intro s m h; cases h)
        have hl := lastReductionOffset_snoc_cwndReduced_quiet a (tr ++ w) t hs
        have hproj : proj ((tr ++ w) ++ [Entry.wire (.cwndReduced t)]) =
            proj (tr ++ w) ++ [.cwndReduced t] := by
          simp [proj, List.filterMap_append, Entry.event?]
        unfold reducedThisWindow at ih' ⊢
        rw [hl, hsn, hproj, TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced]
        exact ih'
      · exact reducedThisWindow_snoc_cut a _ _ (Or.inl ⟨⟨t, rfl⟩, hs⟩)
    · exact reducedThisWindow_snoc_cut a _ _ (Or.inr ⟨t, y, rfl⟩)
    · rw [reducedThisWindow_snoc_urgent]; exact ih'

/-- Quiet entries send no data, and leave the last reduction's
offset or set it to the data sent so far. -/
theorem reductionOffsets_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, QuietEntry e) :
    sentNew a (tr ++ es) = sentNew a tr ∧
    (lastReductionOffset a (tr ++ es) = lastReductionOffset a tr ∨
      lastReductionOffset a (tr ++ es) = some (sentNew a tr)) := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    obtain ⟨ihs, ihl⟩ := ih (fun e' he' => hes e' (List.mem_append_left _ he'))
    rw [← List.append_assoc]
    have he : QuietEntry e := hes e (List.mem_append_right _ (List.mem_singleton_self _))
    have hns : ∀ s m, e ≠ .sent s m := by
      rcases he with (⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩) | ⟨t, n, rfl⟩ <;> intro s m h <;> cases h
    refine ⟨by rw [TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ hns, ihs], ?_⟩
    rcases he with (⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩) | ⟨t, n, rfl⟩
    · obtain ⟨-, -, hlro⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs a (tr ++ w) t cv
      rw [hlro]
      cases congestionNow (tr ++ w) with
      | none => exact ihl
      | some pc =>
        dsimp only
        split_ifs
        · right; rw [ihs]
        · exact ihl
    · cases hs : congestionSignal a (tr ++ w)
      · rw [lastReductionOffset_snoc_cwndReduced_quiet a _ t hs]; exact ihl
      · right; rw [lastReductionOffset_snoc_cut a _ _ (Or.inl ⟨⟨t, rfl⟩, hs⟩), ihs]
    · right; rw [lastReductionOffset_snoc_cut a _ _ (Or.inr ⟨t, y, rfl⟩), ihs]
    · rw [lastReductionOffset_snoc_urgent]; exact ihl

/-- A receive that leaves SND.UNA keeps the window's reduction. -/
theorem reducedThisWindow_snoc_rx_same (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore)
    (hun : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una) :
    reducedThisWindow a (tr ++ [.received x m]) = reducedThisWindow a tr := by
  have hlro : lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
    unfold lastReductionOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rfl
  unfold reducedThisWindow
  rw [hlro,
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a tr _ (fun s m h => by cases h),
    TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received,
    TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received]
  simp only [hun, TcpProtoSpec.SendStream.lt32_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- A non-SYN receive names no peer SYN. -/
theorem peerSyns_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    peerSyns (p ++ [.received x]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hni : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; simp [h]
  have hnsa : x.seg.isSynAck = false := by unfold Segment.isSynAck; simp [h]
  have h1 : (rxs (p ++ [.received x])).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
    rw [hrxs, List.find?_append]
    cases (rxs p).find? _ with
    | some _ => rfl
    | none => simp [hni]
  have h2 : (withPrefix (p ++ [.received x])).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) =
      (withPrefix p).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.findSome?_append]
    cases (withPrefix p).findSome? _ with
    | some _ => rfl
    | none =>
      simp only [List.findSome?_cons, List.findSome?_nil, hnsa, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      rfl
  dsimp only
  rw [h1]
  exact congrArg (fun o => List.filterMap id
    [Option.map (fun x => x.seg) (List.find? (fun r => r.seg.isInitialSyn && r.d.action == .process) (rxs p)), o]) h2

theorem txs_snoc_rx (p : List Event) (x : Rx) : txs (p ++ [.received x]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

theorem ecnMayMark_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    ecnMayMark (p ++ [.received x]) = ecnMayMark p :=
  TcpLayerEcnRefused.ecnMayMark_snoc_kept (peerSyns_snoc_nonsyn p x h)
    (TcpLayerEcnRefused.refusesEcn_of_no_syn h)

theorem ecnRequired_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    ecnRequired (p ++ [.received x]) = ecnRequired p :=
  TcpLayerEcnRefused.ecnRequired_snoc_kept (peerSyns_snoc_nonsyn p x h)
    (TcpLayerEcnRefused.refusesEcn_of_no_syn h)

/-- A non-SYN receive keeps the peer's processed SYN. -/
theorem peerSyn_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    peerSyn (p ++ [.received x]) = peerSyn p := by
  unfold peerSyn
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  rw [hrxs, List.find?_append]
  cases (rxs p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | some _ => rfl
  | none => simp [Segment.isSyn, h]

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- **A quiet same-ACK reaction moves no reduction** (RFC 3168 section 6.1.2):
when the reaction `rs` after the receive projects to no protocol event, holds
no loss detection, and every congestion record in it that strictly lowers cwnd
is the first record and falls in SACK loss recovery (`hdrop`: recovery
deflation, `isRecoveryDeflation`, the pipe limit of RFC 6675), while an
ECN-Echo with ECN on falls in the reduced window (`hin`), the log's last
reduction is the one before the receive. A strict drop is deflation, so no
`strictDrop`; an ECN-Echo at one segment is not fresh, since the window is
already reduced (ecn_sync clause 7), so no `floorEce`. Natively the SACK
recovery limit (`congestion::sack_window`, crates/layers/tcp/src/congestion.rs:222,
from `sack_recovery` on a duplicate ACK in fast recovery) is the one same-ACK
drop outside `handle_ece`'s cut; witness crates/layers/tcp/tests/suite/loss_entry_window.rs
`ece_duplicate_ack_in_sack_recovery_lowers_cwnd`. -/
theorem lastReductionOffset_quiet_keep {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {c : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hrs : ∀ e ∈ rs, QuietEntry e) (hp : proj rs = [])
    (hin : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val ≠ c.send.iss.val →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)
    (hissRs : c.send.una.val = c.send.iss.val → ∀ t cv, Entry.congestion t cv ∉ rs)
    (hloss : ∀ t y, Entry.lossDetected t y ∉ rs)
    (hdrop : ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
      congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
      cv.cwnd < pc.cwnd →
      (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
      (inRecovery inc.agreed (entries inc.log) = true ∨
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
      sackAgreed inc.proto = true) :
    lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ rs) =
      lastReductionOffset inc.agreed (entries inc.log) := by
  obtain ⟨-, o2, -, -, -, -, o7, -, -⟩ := hm.ecn_sync hft
  have hP : ∀ n, n ≤ rs.length →
      lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ rs.take n) =
        lastReductionOffset inc.agreed (entries inc.log) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.take_zero, List.append_nil]
      unfold lastReductionOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      rfl
    | succ n ih =>
      intro hn
      have hlt : n < rs.length := hn
      have ih' := ih (Nat.le_of_lt hlt)
      have hget : rs[n]? = some rs[n] := List.getElem?_eq_getElem hlt
      have hmem : rs[n] ∈ rs := List.getElem_mem hlt
      rw [List.take_add_one, hget, Option.toList_some, ← List.append_assoc]
      rcases hrs _ hmem with (⟨t, cv, hce⟩ | ⟨t, hce⟩ | ⟨t, y, hce⟩) | ⟨t, k, hce⟩
      · -- a congestion record: no strict drop outside deflation and no fresh echo
        have hreact : ∀ e ∈ rs.take n, e.isReaction = true := by
          intro e he
          have he' := List.mem_of_mem_take he
          rcases hrs e he' with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨t1, y1, rfl⟩) | ⟨_, _, rfl⟩
          · rfl
          · rfl
          · exact absurd he' (hloss t1 y1)
          · rfl
        have hQ : entries inc.log ++ [Entry.received x m] ++ rs.take n =
            entries inc.log ++ Entry.received x m :: rs.take n := by simp
        have htrig := TcpLayerTopDataProcTail.lastTrigger_append_head_react (entries inc.log)
          (Entry.received x m) (rs.take n) rfl hreact
        have htake := TcpLayerTopDataProcTail.take_append_head_react (entries inc.log)
          (Entry.received x m) (rs.take n)
        have hdropL := TcpLayerTopDataProcTail.drop_append_head_react (entries inc.log)
          (Entry.received x m) (rs.take n)
        rw [hQ] at ih' ⊢
        rw [hce]
        obtain ⟨-, -, hlro⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs inc.agreed
          (entries inc.log ++ Entry.received x m :: rs.take n) t cv
        rw [hlro]
        cases hpc : congestionNow (entries inc.log ++ Entry.received x m :: rs.take n) with
        | none => exact ih'
        | some pc =>
          dsimp only
          split_ifs with hif
          · exfalso
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hif
            rcases hif with ⟨⟨hcw, hnd⟩, -⟩ | ⟨-, hfl⟩
            · -- a strict drop is SACK recovery deflation
              obtain ⟨hfirst, hrec, hsack⟩ := hdrop n t cv pc (by rw [hget, hce]) hpc hcw
              have hnoc : (rs.take n).any Entry.isCongestion = false := by
                rw [List.any_eq_false]
                intro e he hc
                obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp he
                rw [List.getElem?_take] at hk0
                split at hk0
                · rename_i hk0n
                  cases e with
                  | congestion t' cv' => exact hfirst k0 hk0n t' cv' hk0
                  | _ => cases hc
                · cases hk0
              have hsack' : sackAgreed (proj (entries inc.log)) = true := hsack
              have hdefl : isRecoveryDeflation inc.agreed
                  (entries inc.log ++ Entry.received x m :: rs.take n) = true := by
                unfold isRecoveryDeflation
                rw [htrig]
                dsimp only
                rw [hdropL, htake, hnoc, hsack']
                rcases hrec with h | h <;> simp [h]
              rw [hdefl] at hnd
              cases hnd
            · -- an echo at one segment in the reduced window is not fresh
              rw [htrig] at hfl
              dsimp only at hfl
              rw [htake, ih'] at hfl
              simp only [Bool.and_eq_true, beq_iff_eq] at hfl
              obtain ⟨⟨⟨-, hece⟩, hmay⟩, hfresh⟩ := hfl
              have hne : c.send.una.val ≠ c.send.iss.val := fun e => hissRs e t cv (hce ▸ hmem)
              have hred := o7 (hin hece (o2 hmay) hne)
              unfold reducedThisWindow at hred
              cases hl : lastReductionOffset inc.agreed (entries inc.log) with
              | none => rw [hl] at hred; cases hred
              | some off =>
                rw [hl] at hfresh
                simp only [hl] at hred
                simp only [Bool.not_eq_true'] at hfresh
                rw [hred] at hfresh
                cases hfresh
          · exact ih'
      · -- `cwndReduced` projects to a protocol event
        exfalso
        have hall : proj (rs.take (n + 1) ++ rs.drop (n + 1)) = [] := by
          rw [List.take_append_drop]; exact hp
        rw [List.take_add_one, hget, Option.toList_some, TcpLayerTopDataRfc.proj_append,
          TcpLayerTopDataRfc.proj_append, hce,
          show proj [Entry.wire (Event.cwndReduced t) (Message := Msg)] = [.cwndReduced t] from rfl]
          at hall
        simp at hall
      · exact absurd (hce ▸ hmem) (hloss t y)
      · rw [hce, lastReductionOffset_snoc_urgent]
        exact ih'
  have h := hP rs.length (Nat.le_refl _)
  rwa [List.take_length] at h

#print axioms lastReductionOffset_quiet_keep

/-- `hquietRed` of `same_ack_ecn_sync_open` for the same-ACK quiet reaction after an optional
urgent report, `optEntry u (report urgent) ++ quietReaction c c' t cut`: it holds no loss
detection, and with nothing projected (no `cwndReduced`, so no cut record) its one possible
congestion record is the row's new values after the receive and the report, which keep the old
log's congestion values (`hcongL`, the row's cwnd); so a strict drop is `c'` lowering cwnd
without a cut, which `hdrop` places in SACK loss recovery. -/
theorem quietReaction_quietRed {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {t : Nat} {u : Option Nat} {cut : Bool} {rs : List (Entry Msg)}
    (hrs : rs = TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report t (.urgent n)) ++
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t cut)
    (hcongL : ∀ pc, congestionNow (entries inc.log) = some pc → pc.cwnd = c.congestion.cwnd.val)
    (hdrop : cut = false → c'.congestion.cwnd.val < c.congestion.cwnd.val →
      (inRecovery inc.agreed (entries inc.log) = true ∨
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
      sackAgreed inc.proto = true)
    (hp : proj rs = []) :
    (∀ t y, Entry.lossDetected t y ∉ rs) ∧
    ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
      congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
      cv.cwnd < pc.cwnd →
      (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
      (inRecovery inc.agreed (entries inc.log) = true ∨
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
      sackAgreed inc.proto = true := by
  have hrx : congestionNow (entries inc.log ++ [Entry.received x m]) =
      congestionNow (entries inc.log) :=
    TcpLayerTopDataProcSnd.congestionNow_snoc_rx _ x m
  have hrep : ∀ n, congestionNow (entries inc.log ++ [Entry.received x m,
      Entry.report t (.urgent n)]) = congestionNow (entries inc.log) := by
    intro n
    rw [show entries inc.log ++ [Entry.received x m, Entry.report t (.urgent n)] =
        (entries inc.log ++ [Entry.received x m]) ++ [Entry.report t (.urgent n)] by simp,
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
        (fun _ _ h => by cases h) (fun _ _ h => by cases h), hrx]
  by_cases hsame : c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.ssthresh = c.congestion.ssthresh ∧ c'.ecn.reduced_until = c.ecn.reduced_until
  · -- no congestion record
    have hq : (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t cut : List (Entry Msg)) =
        [] := by
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      simp only [hsame, and_self, ↓reduceIte]
    rw [hq, List.append_nil] at hrs
    subst hrs
    cases u with
    | none =>
      refine ⟨fun _ _ h => by simp at h, fun i _ _ _ hi => ?_⟩
      simp at hi
    | some n =>
      refine ⟨fun _ _ h => by simp at h, fun i _ _ _ hi => ?_⟩
      rcases i with _ | i <;> simp at hi
  · have hq : (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t cut : List (Entry Msg)) =
        Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩ :: TcpLayerTopDataProcBurst.optCwnd cut t := by
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      simp only [hsame, ↓reduceIte]
    rw [hq] at hrs
    cases cut with
    | true =>
      -- a cut records `cwndReduced`, which projects
      exfalso
      subst hrs
      cases u <;> simp [proj, Entry.event?] at hp
    | false =>
      rw [TcpLayerTopDataProcBurst.optCwnd_false] at hrs
      subst hrs
      have hpc0 : ∀ pc, congestionNow (entries inc.log) = some pc →
          c'.congestion.cwnd.val < pc.cwnd →
          (inRecovery inc.agreed (entries inc.log) = true ∨
            (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
          sackAgreed inc.proto = true := by
        intro pc hpc hlt
        rw [hcongL pc hpc] at hlt
        exact hdrop rfl hlt
      cases u with
      | none =>
        refine ⟨fun _ _ h => by simp at h, fun i t' cv pc hi hpc hlt => ?_⟩
        rcases i with _ | i
        · simp only [TcpLayerTopDataProcBurst.optEntry_none, List.nil_append,
            List.getElem?_cons_zero, Option.some.injEq, Entry.congestion.injEq] at hi
          obtain ⟨-, rfl⟩ := hi
          rw [List.take_zero, hrx] at hpc
          exact ⟨fun k hk => absurd hk (Nat.not_lt_zero _), hpc0 pc hpc hlt⟩
        · simp at hi
      | some n =>
        refine ⟨fun _ _ h => by simp at h, fun i t' cv pc hi hpc hlt => ?_⟩
        rcases i with _ | _ | i
        · simp at hi
        · simp only [TcpLayerTopDataProcBurst.optEntry_some, List.singleton_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Entry.congestion.injEq] at hi
          obtain ⟨-, rfl⟩ := hi
          simp only [TcpLayerTopDataProcBurst.optEntry_some, List.singleton_append,
            List.take_succ_cons, List.take_zero] at hpc
          rw [hrep] at hpc
          refine ⟨fun k hk t'' cv' hk' => ?_, hpc0 pc hpc hlt⟩
          rcases k with _ | k
          · simp at hk'
          · omega
        · simp at hi

#print axioms quietReaction_quietRed

end Spec

end TcpLayerTopDataGeneralGoSameAckFields
