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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.NonWire.ReducedThisWindowSnocCongestionOfSet
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Frame.ButKarn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvEcnRow

open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoAdvCong (headEs Quiet3)
open TcpLayerTopDataProcBurst (optCwnd optEntry)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-! # `ecn_sync` of the advancing ACK's processed row, from row facts (`TcpLayerTopDataGeneralGoAdvEcnRow`)

An ACK that moves SND.UNA (RFC 9293 section 3.10.7.4) records the receive,
its RTT sample and urgent report, a congestion record, and, when it takes a
congestion window reduction on ECN-Echo, a `cwndReduced` (RFC 3168 section
6.1.2). This module proves `RowMatchesInc.ecn_sync` of the processed row for
that log from facts about the row the run leaves, with ECN on or off and
the ECN-Echo taken or not:

* the ECN-Echo the receiver owes follows the segment's CE mark and `<CWR>`
  (RFC 3168 section 6.1.3);
* the CWR owed follows the window reduction (`cwndReduced` recorded exactly
  when the row starts to owe CWR anew);
* the reduction window (`reduced_until`, RFC 3168 section 6.1.2, at most one
  reduction per window of data) carries across the ACK
  (`reducedThisWindow_snoc_rx_adv`) given the old row's offsets (`ReductionWindow`), or is
  the new reduction's; the reduction marker (`ReductionMarker`, clause 11)
  carries with it (`adv_reduction_marker_row`);
* the retransmission timer under the hold of RFC 3168 section 6.1.2 (one
  segment of window, ECN-Echo: reset the retransmit timer) stays set and only
  moves later; a reduction at one segment taken on this ACK sets the hold and
  a timer at least an RTO after the ACK.

`adv_ecn_sync_row` is the row form; `TcpLayerTopDataGeneralGoAdvEcn` reads its
row facts from the translated run.
-/

/-! ## The receive's own entries -/

/-- An entry of the advancing ACK's own record before a window cut: its RTT
sample, its urgent report, or its congestion record. -/
def AdvQuiet (e : Entry Msg) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t n, e = .report t (.urgent n)) ∨ (∃ t c, e = .congestion t c)

theorem AdvQuiet.quiet3 {e : Entry Msg} (h : AdvQuiet e) : Quiet3 e := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩
  · exact Or.inl ⟨t, r, rfl⟩
  · exact Or.inr (Or.inl ⟨t, _, rfl⟩)
  · exact Or.inr (Or.inr ⟨t, c, rfl⟩)

theorem AdvQuiet.react {e : Entry Msg} (h : AdvQuiet e) :
    TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩
  · exact Or.inl ⟨t, r, rfl⟩
  · exact Or.inr (Or.inl ⟨t, n, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, c, rfl⟩))

theorem advQuiet_proj {es : List (Entry Msg)} (h : ∀ e ∈ es, AdvQuiet e) : proj es = [] := by
  unfold proj
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  rcases h e he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl

/-- The advancing ACK's RTT sample, urgent report and congestion record. -/
theorem headEs_advQuiet (t : Nat) (optRtt optUrg : Option Nat) (cv : CongestionVars) :
    ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t cv] : List (Entry Msg)), AdvQuiet e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · simp only [headEs, List.mem_append] at he
    rcases he with he | he
    · cases optRtt with
      | none => simp [optEntry] at he
      | some r =>
        simp only [optEntry, List.mem_singleton] at he
        exact Or.inl ⟨t, r, he⟩
    · cases optUrg with
      | none => simp [optEntry] at he
      | some n =>
        simp only [optEntry, List.mem_singleton] at he
        exact Or.inr (Or.inl ⟨t, n, he⟩)
  · rw [List.mem_singleton] at he
    exact Or.inr (Or.inr ⟨t, cv, he⟩)

/-- Every entry of the receive's record after the `.received` one is a reaction. -/
theorem adv_entries_react {es0 : List (Entry Msg)} (hes0 : ∀ e ∈ es0, AdvQuiet e) (red : Bool)
    (t0 : Nat) : ∀ e ∈ es0 ++ optCwnd red t0, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact (hes0 e he).react
  · cases red
    · simp [optCwnd] at he
    · simp only [optCwnd, ↓reduceIte, List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t0, he⟩)))

theorem AdvQuiet.isReaction {e : Entry Msg} (h : AdvQuiet e) : e.isReaction = true := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl

theorem adv_entries_isReaction {es0 : List (Entry Msg)} (hes0 : ∀ e ∈ es0, AdvQuiet e)
    (red : Bool) (t0 : Nat) : ∀ e ∈ es0 ++ optCwnd red t0, e.isReaction = true := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact (hes0 e he).isReaction
  · cases red
    · simp [optCwnd] at he
    · simp only [optCwnd, ↓reduceIte, List.mem_singleton] at he
      rw [he]; rfl

theorem takeWhile_all {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ e ∈ l, p e = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    have ha : p a = true := h a (by simp)
    have ih := takeWhile_all p l (fun e he => h e (by simp [he]))
    simp only [List.takeWhile, ha, ih]

/-- The RTO in force after a trigger followed only by reactions is the RTO
after the whole log. -/
theorem rtoAtReaction_head_react (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (e0 : Entry Msg) (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, e.isReaction = true) :
    rtoAtReaction p a (tr ++ e0 :: rs) tr.length = (rtoAfter p a (tr ++ e0 :: rs)).rto := by
  unfold rtoAtReaction reactionEnd
  dsimp only
  have hdrop : ∀ pre : List (Entry Msg), (pre ++ e0 :: rs).drop (pre.length + 1) = rs := by
    intro pre
    induction pre with
    | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero]
    | cons a t ih =>
      simp only [List.cons_append, List.length_cons, List.drop_succ_cons]
      exact ih
  rw [hdrop tr, takeWhile_all _ rs hrs,
    List.take_of_length_le (by simp only [List.length_append, List.length_cons]; omega)]

/-! ## The reduction window across an advancing ACK -/

/-- An advancing ACK moves the acknowledged stream offset by at most the
octets SND.UNA moves (`ackedStreamOffset` adds their 32-bit difference, less
the SYN's octet). -/
theorem acked_snoc_rx_le (a : Agreed) (p : List Event) (x : Rx) (u u' : Nat)
    (hU : (sndState a p).una = UInt32.ofNat u)
    (hU' : (sndState a (p ++ [.received x])).una = UInt32.ofNat u')
    (hle : u ≤ u') (hspan : u' - u < 2147483648) :
    ackedStreamOffset a (p ++ [.received x]) ≤ ackedStreamOffset a p + (u' - u) := by
  rw [TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received]
  dsimp only
  split
  · rw [hU, hU', TcpLayerTopDataProcPos.ofNat32_sub_toNat hle (by omega)]
    omega
  · omega

/-- A receive that moves SND.UNA keeps the window's reduction while the
acknowledged stream offset stays below the reduction's offset, or no new data
went out since it (RFC 3168 section 6.1.2, `reducedThisWindow`). -/
theorem reducedThisWindow_snoc_rx_adv (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (off d : Nat)
    (hlro : lastReductionOffset a tr = some off)
    (hacc : ackedStreamOffset a (proj tr ++ [.received x]) ≤ ackedStreamOffset a (proj tr) + d)
    (hcase : ackedStreamOffset a (proj tr) + d < off ∨ sentNew a tr ≤ off) :
    reducedThisWindow a (tr ++ [.received x m]) = true := by
  have hlro' : lastReductionOffset a (tr ++ [.received x m]) = some off := by
    unfold lastReductionOffset at hlro ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    exact hlro
  unfold reducedThisWindow
  rw [hlro', TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a tr _ (fun s m h => by cases h),
    TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
  simp only [decide_eq_true_eq]
  omega

/-- An RTT sample, a report and a congestion record keep a reduced window
reduced. -/
theorem reducedThisWindow_append_quiet3 (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, Quiet3 e) (h : reducedThisWindow a tr = true) :
    reducedThisWindow a (tr ++ es) = true := by
  induction es using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w e ih =>
    rw [← List.append_assoc]
    have ih' := ih (fun e' he' => hes e' (List.mem_append_left _ he'))
    rcases hes e (List.mem_append_right _ (List.mem_singleton_self _)) with
      ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, cv, rfl⟩
    · have hl : lastReductionOffset a (tr ++ w ++ [Entry.rtt t r]) =
          lastReductionOffset a (tr ++ w) := by
        unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
      unfold reducedThisWindow at ih' ⊢
      rw [hl, TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h),
        show proj (tr ++ w ++ [Entry.rtt t r]) = proj (tr ++ w) by
          rw [TcpLayerTopDataRfc.proj_append,
            show proj [Entry.rtt t r] = ([] : List Event) from rfl, List.append_nil]]
      exact ih'
    · have hl : lastReductionOffset a (tr ++ w ++ [Entry.report t rep]) =
          lastReductionOffset a (tr ++ w) := by
        unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
      unfold reducedThisWindow at ih' ⊢
      rw [hl, TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h),
        show proj (tr ++ w ++ [Entry.report t rep]) = proj (tr ++ w) by
          rw [TcpLayerTopDataRfc.proj_append,
            show proj [Entry.report t rep] = ([] : List Event) from rfl, List.append_nil]]
      exact ih'
    · exact TcpLayerTopDataGeneralGoSameAckFields.reducedThisWindow_snoc_congestion_true a _ t cv ih'

/-- An RTT sample, a report and a congestion record send no data, and leave
the last reduction's offset or set it to the data sent so far. -/
theorem lastReductionOffset_append_quiet3 (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, Quiet3 e) :
    sentNew a (tr ++ es) = sentNew a tr ∧
    (lastReductionOffset a (tr ++ es) = lastReductionOffset a tr ∨
      lastReductionOffset a (tr ++ es) = some (sentNew a tr)) := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    obtain ⟨ihs, ihl⟩ := ih (fun e' he' => hes e' (List.mem_append_left _ he'))
    rw [← List.append_assoc]
    have he : Quiet3 e := hes e (List.mem_append_right _ (List.mem_singleton_self _))
    have hns : ∀ s m, e ≠ .sent s m := by
      rcases he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, cv, rfl⟩ <;> intro s m h <;> cases h
    refine ⟨by rw [TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ hns, ihs], ?_⟩
    rcases he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, cv, rfl⟩
    · have hl : lastReductionOffset a (tr ++ w ++ [Entry.rtt t r]) =
          lastReductionOffset a (tr ++ w) := by
        unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
      rw [hl]; exact ihl
    · have hl : lastReductionOffset a (tr ++ w ++ [Entry.report t rep]) =
          lastReductionOffset a (tr ++ w) := by
        unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
      rw [hl]; exact ihl
    · obtain ⟨-, -, hlro⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs a (tr ++ w) t cv
      rw [hlro]
      cases congestionNow (tr ++ w) with
      | none => exact ihl
      | some pc =>
        dsimp only
        split_ifs
        · right; rw [ihs]
        · exact ihl

#print axioms lastReductionOffset_append_quiet3

/-! ## `ecn_sync` of the processed row -/

/-- The reduction window's offsets (RFC 3168 section 6.1.2): while the window
of the last reduction runs (`reduced_until` above SND.UNA, or no new data
sent past it), the log has a last reduction at offset `off`; while SND.UNA is
below `reduced_until`, either no new data went out since that reduction or
the acknowledged stream offset plus the octets up to `reduced_until` is at
most `off`; and while the end of sent data is at most `reduced_until`, no
new data went out since it. A sent FIN can count in `reduced_until` while
contributing no data, which accounts for the first disjunct. These facts
carry the window across an ACK that moves SND.UNA. -/
def ReductionWindow {Bf Rn : Type} (c : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  (c.send.una.val < c.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
    ∃ off, lastReductionOffset inc.agreed (entries inc.log) = some off ∧
      (c.send.una.val < c.ecn.reduced_until.val →
        sentNew inc.agreed (entries inc.log) ≤ off ∨
        ackedStreamOffset inc.agreed inc.proto + (c.ecn.reduced_until.val - c.send.una.val) ≤ off) ∧
      ((TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val → sentNew inc.agreed (entries inc.log) ≤ off)

/-- Clause 11 of `RowMatchesInc.ecn_sync` for a row and a log (RFC 3168
section 6.1.2, `MarkerCovers`): with ECN agreed or in SYN-SENT, at the log's
last reduction offset the octets from `reduced_until` to the data end
(counted from ISS + 1 at least) were all sent after that reduction. -/
def ReductionMarker {Bf Rn : Type} (c : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  MarkerCovers (c.agreed.ecn = .On ∨ c.state = .SynSent) inc.agreed (entries inc.log)
    (TcpLayerTier1.eceDataEnd c.send).val c.send.iss.val c.ecn.reduced_until.val

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `ReductionWindow` of the processed row after an ACK that moves SND.UNA,
for the record's new log of `adv_ecn_sync_row`, from the old row's: a new
reduction (`cwndReduced` answering the ECN-Echo) opens the window at
SND.MAX with nothing sent since; otherwise the receive's own entries send no
data and either keep the last reduction, whose window SND.UNA moves into, or
record a reduction at the data sent so far. -/
theorem adv_reduction_window_row {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es0 : List (Entry Msg)} {red : Bool} {t0 : Nat}
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hes0 : ∀ e ∈ es0, AdvQuiet e)
    (huna : c.send.una.val ≤ c'.send.una.val)
    (hspan : c'.send.una.val - c.send.una.val < 2147483648)
    (hmax : c'.send.max = c.send.max) (hfin : c'.send.fin = c.send.fin)
    (hcase : (red = false ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (red = true ∧ c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: es0) = true))
    (hE : ReductionWindow c inc) :
    ReductionWindow c' (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))) := by
  unfold ReductionWindow
  intro hg
  have hent : entries (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).log =
      entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd red t0) := procInc_entries _ _
  have hproto : (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).proto =
      inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd red t0) :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m _
  have hagrI : (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ es0, Quiet3 e := fun e he => (hes0 e he).quiet3
  have hlrx : lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m]) =
      lastReductionOffset inc.agreed (entries inc.log) := by
    unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
  have hsrx : sentNew inc.agreed (entries inc.log ++ [Entry.received x m]) =
      sentNew inc.agreed (entries inc.log) :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
  obtain ⟨hs0, hl0⟩ := lastReductionOffset_append_quiet3 inc.agreed
    (entries inc.log ++ [Entry.received x m]) es0 hq3
  rw [hsrx] at hs0
  rw [hsrx, hlrx] at hl0
  rw [hent, hproto, hagrI]
  rcases hcase with ⟨h0, -, hc2⟩ | ⟨h1, -, hc2, hsig⟩
  · subst h0
    have hlog : entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd false t0) =
        (entries inc.log ++ [Entry.received x m]) ++ es0 := by simp
    have hpr : inc.proto ++ [.received x] ++ proj (es0 ++ optCwnd false t0) =
        inc.proto ++ [.received x] := by
      rw [TcpLayerTopDataRfc.proj_append, advQuiet_proj hes0,
        show proj (optCwnd false t0 : List (Entry Msg)) = [] from rfl, List.append_nil,
        List.append_nil]
    have dataEnd := TcpLayerTier1.eceDataEnd_congr hfin hmax
    rw [hlog, hpr, hs0, hc2, dataEnd]
    rw [hc2, dataEnd] at hg
    rcases hl0 with hkeep | hset
    · have hg0 : c.send.una.val < c.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val :=
        hg.imp (fun h => Nat.lt_of_le_of_lt huna h) id
      obtain ⟨off, hlro, h1, h2⟩ := hE hg0
      refine ⟨off, by rw [hkeep]; exact hlro, fun hlt => ?_, h2⟩
      rcases h1 (Nat.lt_of_le_of_lt huna hlt) with hs | ha
      · exact Or.inl hs
      · right
        have hacc := acked_snoc_rx_le inc.agreed inc.proto x _ _ hU huna' huna hspan
        omega
    · exact ⟨_, hset, fun _ => Or.inl (le_refl _), fun _ => le_refl _⟩
  · subst h1
    have hlog : entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd true t0) =
        (entries inc.log ++ Entry.received x m :: es0) ++ [Entry.wire (.cwndReduced t0)] := by
      simp [optCwnd]
    have hns : sentNew inc.agreed ((entries inc.log ++ Entry.received x m :: es0) ++
        [Entry.wire (.cwndReduced t0)]) =
        sentNew inc.agreed (entries inc.log ++ Entry.received x m :: es0) :=
      TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
    rw [hlog, hns, TcpLayerTopDataGeneralGoSameAckFields.lastReductionOffset_snoc_cut _ _ _
      (Or.inl ⟨⟨t0, rfl⟩, hsig⟩)]
    exact ⟨_, rfl, fun _ => Or.inl (le_refl _), fun _ => le_refl _⟩

#print axioms adv_reduction_window_row

/-- The receive and its RTT sample and urgent report keep the log's last
reduction (RFC 3168 section 6.1.2). -/
theorem lastReductionOffset_rx_head (a : Agreed) (L : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (t : Nat) (optRtt optUrg : Option Nat) :
    lastReductionOffset a (L ++ Entry.received x m :: headEs t optRtt optUrg) =
      lastReductionOffset a L := by
  have hrx : ∀ tr : List (Entry Msg), lastReductionOffset a (tr ++ [Entry.received x m]) =
      lastReductionOffset a tr := fun tr => by
    unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
  have hrtt : ∀ (tr : List (Entry Msg)) (r : Nat),
      lastReductionOffset a (tr ++ [Entry.rtt t r]) = lastReductionOffset a tr := fun tr r => by
    unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
  have hurg := TcpLayerTopDataGeneralGoSameAckFields.lastReductionOffset_snoc_urgent a
  cases optRtt with
  | none =>
    cases optUrg with
    | none =>
      rw [show L ++ Entry.received x m :: headEs t none none = L ++ [Entry.received x m] by
        simp [headEs, optEntry]]
      exact hrx L
    | some n =>
      rw [show L ++ Entry.received x m :: headEs t none (some n) =
          (L ++ [Entry.received x m]) ++ [Entry.report t (.urgent n)] by simp [headEs, optEntry],
        hurg, hrx]
  | some r =>
    cases optUrg with
    | none =>
      rw [show L ++ Entry.received x m :: headEs t (some r) none =
          (L ++ [Entry.received x m]) ++ [Entry.rtt t r] by simp [headEs, optEntry],
        hrtt, hrx]
    | some n =>
      rw [show L ++ Entry.received x m :: headEs t (some r) (some n) =
          ((L ++ [Entry.received x m]) ++ [Entry.rtt t r]) ++ [Entry.report t (.urgent n)] by
          simp [headEs, optEntry],
        hurg, hrtt, hrx]

/-- **An advancing ACK's own entries record no new reduction** (RFC 3168
section 6.1.2): the receive, its RTT sample and urgent report keep the log's
last reduction, and its congestion record is a reduction only as a strict drop
answering a congestion signal outside recovery deflation, or at one segment
after a fresh ECN-Echo. An ACK of new data enters no fast retransmit, so the
signal is a processed ECN-Echo that may mark (`P` below); `hsome` gives that
such an echo falls in a window already reduced (it is not fresh) and that the
record is no strict drop outside recovery. With no previous congestion record
the record sets no reduction. -/
theorem adv_noNew_reduction (a : Agreed) (L : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (t : Nat) (optRtt optUrg : Option Nat) (cv : CongestionVars)
    (hsome : ∀ pc, congestionNow L = some pc →
      acksNew a (proj L) x = true ∧
      ((x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj L)) = true →
        (∃ off, lastReductionOffset a L = some off ∧
          (ackedStreamOffset a (proj L) < off ∨ sentNew a L ≤ off)) ∧
        (cv.cwnd < pc.cwnd → inRecovery a L = true ∨ (lossEpisode a L).1.isSome = true))) :
    lastReductionOffset a
        (L ++ [Entry.received x m] ++ (headEs t optRtt optUrg ++ [Entry.congestion t cv])) =
      lastReductionOffset a L := by
  have happ : L ++ [Entry.received x m] ++ (headEs t optRtt optUrg ++ [Entry.congestion t cv]) =
      (L ++ Entry.received x m :: headEs t optRtt optUrg) ++ [Entry.congestion t cv] := by simp
  have hlro := lastReductionOffset_rx_head a L x m t optRtt optUrg
  obtain ⟨-, -, hc⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs a
    (L ++ Entry.received x m :: headEs t optRtt optUrg) t cv
  rw [happ, hc, TcpLayerTopDataGeneralGoAdvCong.congestionNow_head]
  cases hcn : congestionNow L with
  | none => exact hlro
  | some pc =>
    obtain ⟨hnew, hecho⟩ := hsome pc hcn
    have hreact : ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)), e.isReaction = true :=
      TcpLayerTopDataGeneralGoAdvCong.headEs_react t optRtt optUrg
    have htrig := TcpLayerTopDataProcTail.lastTrigger_append_head_react L (Entry.received x m)
      (headEs t optRtt optUrg) rfl hreact
    have htake := TcpLayerTopDataProcTail.take_append_head_react L (Entry.received x m)
      (headEs t optRtt optUrg)
    have hdrop := TcpLayerTopDataProcTail.drop_append_head_react L (Entry.received x m)
      (headEs t optRtt optUrg)
    have hnd : isDuplicateAck a (proj L) x = false := by
      cases d : isDuplicateAck a (proj L) x
      · rfl
      · rw [acksNew_false_of_duplicate d] at hnew; cases hnew
    have hsig : congestionSignal a (L ++ Entry.received x m :: headEs t optRtt optUrg) =
        (x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj L)) := by
      unfold congestionSignal; rw [htrig]; simp [htake, entersFastRecovery, hnd]
    have hdefl : isRecoveryDeflation a (L ++ Entry.received x m :: headEs t optRtt optUrg) =
        (inRecovery a L || (lossEpisode a L).1.isSome) := by
      unfold isRecoveryDeflation; rw [htrig]
      simp [htake, hdrop, TcpLayerTopDataGeneralGoAdvCong.headEs_noCong, hnew]
    dsimp only
    rw [hsig, hdefl, htrig]
    dsimp only
    simp only [htake, hlro]
    cases hP : (x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj L))
    · simp
    · obtain ⟨⟨off, hoff, hlt⟩, hdec⟩ := hecho hP
      simp only [hoff]
      by_cases hcw : cv.cwnd < pc.cwnd
      · rcases hdec hcw with hd | hd <;> rcases hlt with hl | hl <;> simp [hd, hl]
      · rcases hlt with hl | hl <;> simp [hcw, hl]

#print axioms adv_noNew_reduction

/-- `adv_noNew_reduction` from the old row's records: an ECN-Echo that may
mark has ECN agreed (`ecn_sync` clause 2); without a new reduction it falls in
the reduced window (`hquiet`, `handle_ece` returns at its guard), whose last
reduction's offset `ecn_sync` clause 9 gives; a record below the previous one
comes from fast recovery (`cong_sync`), since outside it the run keeps cwnd
(`hcw`). -/
theorem adv_noNew_of_row {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    {red : Bool}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (before : established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hquiet : established inc.agreed inc.proto = true → red = false →
      x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)
    (hcw : established inc.agreed inc.proto = true → red = false →
      x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.congestion.recovery ≠ .Fast → c.congestion.cwnd.val ≤ cv.cwnd) :
    red = false →
      lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++
          (headEs t optRtt optUrg ++ [Entry.congestion t cv])) =
        lastReductionOffset inc.agreed (entries inc.log) := by
  intro hr
  refine adv_noNew_reduction inc.agreed (entries inc.log) x m t optRtt optUrg cv
    (fun pc hpc => ⟨hnew, fun hP => ?_⟩)
  have hestL : established inc.agreed inc.proto = true := by
    rcases before with h | h
    · exact h
    · rw [h] at hpc; cases hpc
  have hece : x.seg.header.flags.ece = true := by
    simp only [Bool.and_eq_true] at hP; exact hP.1.2
  have hmk : ecnMayMark inc.proto = true := by
    simp only [Bool.and_eq_true] at hP; exact hP.2
  obtain ⟨-, o2, -, -, -, -, -, -, hE, -, -⟩ := hm.ecn_sync hft
  have hon : c.agreed.ecn = .On := o2 hmk
  have hg := hquiet hestL hr hece hon
  obtain ⟨off, hoff, hun, hde⟩ := hE hg
  refine ⟨⟨off, hoff, ?_⟩, fun hlt => ?_⟩
  · rcases hg with hlt | hle
    · rcases hun hlt with h | h
      · exact Or.inr h
      · exact Or.inl (show ackedStreamOffset inc.agreed inc.proto < off by omega)
    · exact Or.inr (hde hle)
  · obtain ⟨⟨c0, hc0, hcw0, -, -⟩, -, -, -, -, hiff, -⟩ := hm.cong_sync hft hestL
    by_cases hf : c.congestion.recovery = .Fast
    · exact hiff.mp hf
    · rw [hpc] at hc0
      obtain rfl := Option.some.inj hc0
      have := hcw hestL hr hece hon hf
      omega

#print axioms adv_noNew_of_row

/-- `ReductionMarker` of the processed row after an ACK that moves SND.UNA,
for the record's new log of `adv_ecn_sync_row`, from the old row's (RFC 3168
section 6.1.2): with no new reduction the receive's own entries send nothing
and keep the last reduction, `reduced_until`, the data end and ISS (a
reduction they record anew is `hnew`'s); a new reduction (`cwndReduced`
answering the ECN-Echo) sits at the data sent so far with `reduced_until` at
the data end, which is at least ISS + 1 (`hcut`). -/
theorem adv_reduction_marker_row {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es0 : List (Entry Msg)} {red : Bool} {t0 : Nat}
    (hes0 : ∀ e ∈ es0, AdvQuiet e)
    (hagr : c'.agreed.ecn = .On → c.agreed.ecn = .On) (hsyn' : c'.state ≠ .SynSent)
    (hiss : c'.send.iss = c.send.iss)
    (hmax : c'.send.max = c.send.max) (hfin : c'.send.fin = c.send.fin)
    (hcase : (red = false ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (red = true ∧ c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: es0) = true))
    (hcut : red = true → c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val)
    (hnew : red = false → (c.agreed.ecn = .On ∨ c.state = .SynSent) →
      lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ es0) =
        some (sentNew inc.agreed (entries inc.log)) →
      lastReductionOffset inc.agreed (entries inc.log) ≠
        some (sentNew inc.agreed (entries inc.log)) →
      max (TcpLayerTier1.eceDataEnd c.send).val (c.send.iss.val + 1) ≤ c.ecn.reduced_until.val)
    (hM : ReductionMarker c inc) :
    ReductionMarker c' (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))) := by
  unfold ReductionMarker MarkerCovers at hM ⊢
  intro g off hoff
  have g0 : c.agreed.ecn = .On ∨ c.state = .SynSent := by
    rcases g with h | h
    · exact .inl (hagr h)
    · exact absurd h hsyn'
  have hent : entries (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).log =
      entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd red t0) := procInc_entries _ _
  have hagrI : (procInc inc (Entry.received x m :: (es0 ++ optCwnd red t0))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ es0, Quiet3 e := fun e he => (hes0 e he).quiet3
  have hlrx : lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m]) =
      lastReductionOffset inc.agreed (entries inc.log) := by
    unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
  have hsrx : sentNew inc.agreed (entries inc.log ++ [Entry.received x m]) =
      sentNew inc.agreed (entries inc.log) :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
  obtain ⟨hs0, hl0⟩ := lastReductionOffset_append_quiet3 inc.agreed
    (entries inc.log ++ [Entry.received x m]) es0 hq3
  rw [hsrx] at hs0
  rw [hsrx, hlrx] at hl0
  have dataEnd := TcpLayerTier1.eceDataEnd_congr hfin hmax
  rw [hent, hagrI] at hoff
  rw [hent, hagrI, dataEnd, hiss]
  rcases hcase with ⟨h0, -, hc2⟩ | ⟨h1, -, hc2, hsig⟩
  · subst h0
    have hlog : entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd false t0) =
        (entries inc.log ++ [Entry.received x m]) ++ es0 := by simp
    rw [hlog] at hoff
    rw [hlog, hs0, hc2]
    by_cases hsame : lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ es0) =
        lastReductionOffset inc.agreed (entries inc.log)
    · rw [hsame] at hoff
      exact hM g0 off hoff
    · have hset := hl0.resolve_left hsame
      have hold : lastReductionOffset inc.agreed (entries inc.log) ≠
          some (sentNew inc.agreed (entries inc.log)) := fun h => hsame (hset.trans h.symm)
      rw [hset] at hoff
      obtain rfl := Option.some.inj hoff
      have hcov := hnew rfl g0 hset hold
      generalize max (TcpLayerTier1.eceDataEnd c.send).val (c.send.iss.val + 1) = X at hcov ⊢
      omega
  · subst h1
    have hlog : entries inc.log ++ Entry.received x m :: (es0 ++ optCwnd true t0) =
        (entries inc.log ++ Entry.received x m :: es0) ++ [Entry.wire (.cwndReduced t0)] := by
      simp [optCwnd]
    have hns : sentNew inc.agreed ((entries inc.log ++ Entry.received x m :: es0) ++
        [Entry.wire (.cwndReduced t0)]) =
        sentNew inc.agreed (entries inc.log ++ Entry.received x m :: es0) :=
      TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
    rw [hlog, TcpLayerTopDataGeneralGoSameAckFields.lastReductionOffset_snoc_cut _ _ _
      (Or.inl ⟨⟨t0, rfl⟩, hsig⟩)] at hoff
    obtain rfl := Option.some.inj hoff
    rw [hlog, hns, hc2]
    have hX : max (TcpLayerTier1.eceDataEnd c.send).val (c.send.iss.val + 1) ≤
        (TcpLayerTier1.eceDataEnd c.send).val := Nat.max_le.mpr ⟨Nat.le_refl _, hcut rfl⟩
    generalize max (TcpLayerTier1.eceDataEnd c.send).val (c.send.iss.val + 1) = X at hX ⊢
    omega

#print axioms adv_reduction_marker_row

/-- A previous congestion record gives the row's window and MSS. With an
unestablished log there is no previous record to match. -/
theorem adv_ecn_prior_window {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (before : established inc.agreed inc.proto = true ∨ congestionNow (entries inc.log) = none) :
    ∀ cv, congestionNow (entries inc.log) = some cv →
      cv.cwnd = c.congestion.cwnd.val ∧ cv.smss = c.congestion.mss.val := by
  intro cv observed
  rcases before with established | absent
  · obtain ⟨⟨old, read, cwnd, _, smss⟩, _⟩ := matched.cong_sync four established
    rw [read] at observed
    obtain rfl := Option.some.inj observed
    exact ⟨cwnd, smss⟩
  · rw [absent] at observed
    cases observed

/-! ## `ecn_sync` after the SACK entry into loss recovery -/

theorem takeWhile_append_stop {α : Type} (p : α → Bool) (e1 : α) (q : List α)
    (he1 : p e1 = false) :
    ∀ l : List α, (∀ e ∈ l, p e = true) → (l ++ e1 :: q).takeWhile p = l
  | [], _ => by simp only [List.nil_append, List.takeWhile, he1]
  | a :: l, h => by
    have ha : p a = true := h a (by simp)
    have ih := takeWhile_append_stop p e1 q he1 l (fun e he => h e (by simp [he]))
    simp only [List.cons_append, List.takeWhile, ha, ih]

/-- The RTO in force after a trigger followed by reactions up to a non-reaction
entry (a loss detection) is the RTO after the trigger and those reactions. -/
theorem rtoAtReaction_head_stop (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (e0 : Entry Msg) (rs : List (Entry Msg)) (e1 : Entry Msg) (q : List (Entry Msg))
    (hrs : ∀ e ∈ rs, e.isReaction = true) (he1 : e1.isReaction = false) :
    rtoAtReaction p a (tr ++ e0 :: (rs ++ e1 :: q)) tr.length =
      (rtoAfter p a (tr ++ e0 :: rs)).rto := by
  unfold rtoAtReaction reactionEnd
  dsimp only
  have hdrop : ∀ pre : List (Entry Msg),
      (pre ++ e0 :: (rs ++ e1 :: q)).drop (pre.length + 1) = rs ++ e1 :: q := by
    intro pre
    induction pre with
    | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero]
    | cons a t ih =>
      simp only [List.cons_append, List.length_cons, List.drop_succ_cons]
      exact ih
  have hlen : (tr ++ e0 :: rs).length = tr.length + 1 + rs.length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [hdrop tr, takeWhile_append_stop Entry.isReaction e1 q he1 rs hrs,
    show tr ++ e0 :: (rs ++ e1 :: q) = (tr ++ e0 :: rs) ++ (e1 :: q) by simp,
    List.take_left' hlen]

/-- The loss detection of the SACK entry is a reduction at the data sent so
far, and its congestion record and `cwndReduced` send nothing and keep it
there (RFC 3168 section 6.1.2, `lastReductionOffset`). -/
theorem lastReductionOffset_append_entry (a : Agreed) (tr : List (Entry Msg)) (t0 : Nat)
    (lost : UInt32) (cv0 : CongestionVars) (red : Bool) :
    sentNew a (tr ++ (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)) =
      sentNew a tr ∧
    lastReductionOffset a
      (tr ++ (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0)) =
      some (sentNew a tr) := by
  have s1 : sentNew a (tr ++ [Entry.lossDetected t0 lost]) = sentNew a tr :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
  have l1 : lastReductionOffset a (tr ++ [Entry.lossDetected t0 lost]) = some (sentNew a tr) :=
    TcpLayerTopDataGeneralGoSameAckFields.lastReductionOffset_snoc_cut _ _ _
      (Or.inr ⟨t0, lost, rfl⟩)
  obtain ⟨s2, l2⟩ := lastReductionOffset_append_quiet3 a (tr ++ [Entry.lossDetected t0 lost])
    [Entry.congestion t0 cv0]
    (fun e he => by rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t0, cv0, he⟩))
  rw [s1] at s2 l2
  rw [l1] at l2
  have l2' : lastReductionOffset a
      (tr ++ [Entry.lossDetected t0 lost] ++ [Entry.congestion t0 cv0]) = some (sentNew a tr) := by
    rcases l2 with h | h <;> exact h
  have hlist : tr ++ (Entry.lossDetected t0 lost :: Entry.congestion t0 cv0 :: optCwnd red t0) =
      tr ++ [Entry.lossDetected t0 lost] ++ [Entry.congestion t0 cv0] ++ optCwnd red t0 := by
    simp
  rw [hlist]
  cases red with
  | false =>
    rw [show (optCwnd false t0 : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact ⟨s2, l2'⟩
  | true =>
    rw [show (optCwnd true t0 : List (Entry Msg)) = [Entry.wire (.cwndReduced t0)] from rfl]
    have s3 : sentNew a (tr ++ [Entry.lossDetected t0 lost] ++ [Entry.congestion t0 cv0] ++
        [Entry.wire (.cwndReduced t0)]) =
        sentNew a (tr ++ [Entry.lossDetected t0 lost] ++ [Entry.congestion t0 cv0]) :=
      TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
    refine ⟨s3.trans s2, ?_⟩
    cases hsg : congestionSignal a (tr ++ [Entry.lossDetected t0 lost] ++ [Entry.congestion t0 cv0])
    · rw [TcpLayerTopDataGeneralGoSameAckFields.lastReductionOffset_snoc_cwndReduced_quiet _ _ _ hsg]
      exact l2'
    · rw [TcpLayerTopDataGeneralGoSameAckFields.lastReductionOffset_snoc_cut _ _ _
        (Or.inl ⟨⟨t0, rfl⟩, hsg⟩), s2]

#print axioms lastReductionOffset_append_entry

end TcpLayerTopDataGeneralGoAdvEcnRow
