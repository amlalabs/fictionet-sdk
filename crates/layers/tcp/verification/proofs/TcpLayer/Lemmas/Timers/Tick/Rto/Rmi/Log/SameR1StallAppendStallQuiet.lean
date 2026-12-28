import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRtoRmiQuiet (cwOpt)
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoRmiLog

section
variable {M : Type}

/-- The kinds of entry after the `.timerExpired` of an RTO backoff. -/
def RestKind (t : Nat) (e : Entry M) : Prop :=
  (∃ c, e = Entry.congestion t c) ∨ e = Entry.wire (Event.cwndReduced t) ∨
    e = Entry.negativeAdvice t ∨ e = Entry.report t .excessiveRetransmission

theorem restKind_nonTxRx {t : Nat} {e : Entry M} (h : RestKind t e) : IsNonWireTxRx e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl <;>
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩

theorem timerExpired_nonTxRx (t : Nat) : IsNonWireTxRx (Entry.timerExpired t : Entry M) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h)⟩

theorem proj_snoc_rest {t : Nat} {e : Entry M} (h : RestKind t e) (q : List (Entry M)) :
    ∃ cr, proj (q ++ [e]) = cwOpt cr t (proj q) := by
  rw [TcpLayerTopDataRfc.proj_append]
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨false, by show _ = proj q; simp [proj, Entry.event?]⟩
  · exact ⟨true, rfl⟩
  · exact ⟨false, by show _ = proj q; simp [proj, Entry.event?]⟩
  · exact ⟨false, by show _ = proj q; simp [proj, Entry.event?]⟩

/-! ## 1. Folds over `prefixes` -/

/-- A property of the accumulator kept by every step over the appended entries. -/
theorem foldl_prefixes_append_inv {α β : Type} (f : β → List α × α → β) (init : β)
    (P : β → Prop) : ∀ (ys xs : List α), P ((prefixes xs).foldl f init) →
    (∀ ys1 e ys2, ys = ys1 ++ e :: ys2 → ∀ acc, P acc → P (f acc (xs ++ ys1, e))) →
    P ((prefixes (xs ++ ys)).foldl f init)
  | [], xs, h0, _ => by simpa using h0
  | y :: ys, xs, h0, hs => by
    have h1 : P ((prefixes (xs ++ [y])).foldl f init) := by
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      have := hs [] y ys rfl _ h0
      simpa using this
    have h2 := foldl_prefixes_append_inv f init P ys (xs ++ [y]) h1
      (fun ys1 e ys2 hys acc hacc => by
        have := hs (y :: ys1) e ys2 (by rw [hys]; rfl) acc hacc
        simpa [List.append_assoc] using this)
    simpa [List.append_assoc] using h2

theorem foldl_prefixes_append_inert {α β : Type} (f : β → List α × α → β) (init : β)
    (xs ys : List α) (h : ∀ e ∈ ys, ∀ p acc, f acc (p, e) = acc) :
    (prefixes (xs ++ ys)).foldl f init = (prefixes xs).foldl f init :=
  foldl_prefixes_append_inv f init (· = (prefixes xs).foldl f init) ys xs rfl
    (fun ys1 e ys2 hys acc hacc => by
      rw [h e (by rw [hys]; simp) _ acc, hacc])

theorem mem_of_split {α : Type} {ys ys1 ys2 : List α} {e : α} (h : ys = ys1 ++ e :: ys2) :
    e ∈ ys := by rw [h]; simp

theorem sub_of_split {α : Type} {ys ys1 ys2 : List α} {e : α} (h : ys = ys1 ++ e :: ys2) :
    ∀ x ∈ ys1, x ∈ ys := by intro x hx; rw [h]; simp [hx]

/-! ## 2. The endpoint log of the new connection log -/

theorem entries_map_entry (es : List (Entry M)) : entries (es.map Ev.entry) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, entries, ih]

theorem entries_append_map (L : List (Ev M)) (es : List (Entry M)) :
    entries (L ++ es.map Ev.entry) = entries L ++ es := by
  rw [TcpLayerTopRecoverable.entries_append, entries_map_entry]

theorem sentNew_append_noSent (a : Agreed) :
    ∀ (ys tr : List (Entry M)), (∀ e ∈ ys, ∀ x m, e ≠ Entry.sent x m) →
      sentNew a (tr ++ ys) = sentNew a tr
  | [], tr, _ => by simp
  | y :: ys, tr, h => by
    have h1 : sentNew a (tr ++ [y]) = sentNew a tr := by
      rw [TcpProtoSpec.SendStream.sentNew_snoc a tr y]
      cases y with
      | sent x m => exact absurd rfl (h _ (by simp) x m)
      | _ => rfl
    rw [show tr ++ y :: ys = (tr ++ [y]) ++ ys by simp,
      sentNew_append_noSent a ys (tr ++ [y]) (fun e he => h e (by simp [he])), h1]

theorem dupAcks_after_timer (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    ∀ ys : List (Entry M), (∀ e ∈ ys, RestKind t e) →
      dupAcks a ((tr ++ [Entry.timerExpired t]) ++ ys) = 0 := by
  intro ys hys
  unfold dupAcks
  refine foldl_prefixes_append_inv _ _ (fun n => n = 0) ys _ ?_ ?_
  · show List.foldl _ 0 (prefixes (tr ++ [Entry.timerExpired t])) = 0
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]; rfl
  · intro ys1 e ys2 hsplit acc hacc
    rcases hys e (mem_of_split hsplit) with ⟨c, rfl⟩ | rfl | rfl | rfl <;> exact hacc

/-- The window of data before the episode the timeout ends (RFC 5681 §4.3). -/
def prevAfterTimeout (a : Agreed) (tr : List (Entry M)) : Option PrevLossWindow :=
  match (lossEpisode a tr).1 with
  | some ep => some (PrevLossWindow.mk ep.recover
      ((sndState a (proj tr)).nxt + UInt32.ofNat (max ep.flight 1)))
  | none => (lossEpisode a tr).2

/-- The active recovery episode retains the flight size from its own
loss-detection prefix. Later records can retain or end the episode. -/
theorem lossEpisode_flight_source (a : Agreed) (tr : List (Entry M)) {ep : LossEpisode}
    (active : (lossEpisode a tr).1 = some ep) :
    ∃ before t y, (before, .lossDetected t y) ∈ prefixes tr ∧ ep.flight = flightSize a (proj before) := by
  let source := fun (state : Option LossEpisode × Option PrevLossWindow) (_ : Unit) =>
    ∀ current, state.1 = some current →
      ∃ before t y, (before, .lossDetected t y) ∈ prefixes tr ∧
        current.flight = flightSize a (proj before)
  have every : source (lossEpisode a tr) () := by
    unfold lossEpisode
    apply List.foldl_rel (g := fun (_ : Unit) _ => ()) (b := ()) (r := source)
    · intro _ absent
      cases absent
    · rintro ⟨before, entry⟩ member ⟨held, previous⟩ _ prior current same
      cases entry with
      | lossDetected t y =>
        cases held with
        | none =>
          have eq := Option.some.inj same
          subst current
          exact ⟨before, t, y, member, rfl⟩
        | some old => exact prior current same
      | sent x more =>
        cases held with
        | some old => exact prior current same
        | none =>
          cases previous with
          | none => cases same
          | some window =>
            dsimp only at same
            split at same
            · split at same <;> cases same
            · cases same
      | received x more =>
        cases held with
        | none =>
          cases previous with
          | none => cases same
          | some window =>
            dsimp only at same
            split at same <;> cases same
        | some old =>
          dsimp only at same
          split at same
          · split at same <;> cases same
          · exact prior current same
      | timerExpired _ => cases same
      | _ => exact prior current same
  exact every ep active

#print axioms lossEpisode_flight_source

/-! ## 5. ECN: the reduction is in this window (RFC 3168 §6.1.2) -/

theorem ite_some_of {β : Type} (b : Bool) (S : β) (acc : Option β) (h : acc = some S) :
    (if b = true then some S else acc) = some S := by
  cases b <;> simp [h]

/-! ## 6. The stall of the oldest outstanding position (RFC 9293 §3.8.3) -/

theorem sndState_append_nonTxRx (a : Agreed) :
    ∀ (ys tr : List (Entry M)), (∀ e ∈ ys, IsNonWireTxRx e) →
      sndState a (proj (tr ++ ys)) = sndState a (proj tr)
  | [], tr, _ => by simp
  | y :: ys, tr, h => by
    rw [show tr ++ y :: ys = (tr ++ [y]) ++ ys by simp,
      sndState_append_nonTxRx a ys (tr ++ [y]) (fun e he => h e (by simp [he])),
      TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a tr y (h y (by simp))]

theorem stall_step (cfg : EndpointConfig) (a : Agreed) (y : UInt32) (now : Nat)
    (xs : List (Entry M)) (e : Entry M) (hnt : IsNonWireTxRx e)
    (hnr2 : ∀ t' r, e ≠ Entry.user t' (.setR2 r))
    (hnClose : ∀ t cause, e ≠ .wire (.closed t cause))
    (hnDefer : ∀ t pos syn, e ≠ .lowerDeferred t pos syn)
    (hout : outstanding (sndState a (proj xs)) y = true) :
    thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y ∧
    stalledSince a (xs ++ [e]) y = stalledSince a xs y ∧
    probeTransmissions a (xs ++ [e]) y = probeTransmissions a xs y ∧
    transmissions a (xs ++ [e]) y = transmissions a xs y ∧
    (∀ th, reached a xs y now th = true → reached a (xs ++ [e]) y now th = true) := by
  have hsnd := TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a xs e hnt
  have origin : deferredRtoOrigin a (xs ++ [e]) = deferredRtoOrigin a xs := by
    unfold deferredRtoOrigin
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | wire ev =>
      cases ev with
      | closed t cause => exact (hnClose t cause rfl).elim
      | _ => rfl
    | sent x m => exact (hnt.1 x m rfl).elim
    | received x m => exact (hnt.2.1 x m rfl).elim
    | lowerDeferred t pos syn => exact (hnDefer t pos syn rfl).elim
    | _ => rfl
  have hr2_s : r2Now cfg (xs ++ [e]) = r2Now cfg xs := by
    unfold r2Now settingsNow
    rw [Settings.read_append]
    cases e with
    | user t' c =>
      cases c with
      | setR2 r => exact absurd rfl (hnr2 t' r)
      | _ => rfl
    | _ => rfl
  have hth_s : thresholds cfg a (xs ++ [e]) y = thresholds cfg a xs y := by
    unfold thresholds; rw [hsnd, hr2_s, origin]
  have hst_s := TcpLayerTopTimersUserTimeout.stalledSince_snoc_nonTxRx a xs e y hnt hout
  have hpt_s : probeTransmissions a (xs ++ [e]) y = probeTransmissions a xs y := by
    unfold probeTransmissions
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only; rw [hsnd, hout]
    cases e with
    | sent x m => exact absurd rfl (hnt.1 x m)
    | received r m => exact absurd rfl (hnt.2.1 r m)
    | _ => simp
  have htx_s : transmissions a (xs ++ [e]) y = transmissions a xs y := by
    unfold transmissions
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only; rw [hsnd, hout]
    cases e with
    | sent x m => exact absurd rfl (hnt.1 x m)
    | received r m => exact absurd rfl (hnt.2.1 r m)
    | _ => simp
  have hregime_s : zeroWindowRegime a (proj (xs ++ [e])) = zeroWindowRegime a (proj xs) := by
    simp only [zeroWindowRegime, adoptedZero, effectiveWindow, hsnd]
  have oldest : earliestRtoPosition a (xs ++ [e]) = earliestRtoPosition a xs := by
    unfold earliestRtoPosition earliestOutstanding
    rw [hsnd, origin]
  have clock : rtoStallSince a (xs ++ [e]) y = rtoStallSince a xs y := by
    unfold rtoStallSince rtoProbeSince ordinaryRtoStallSince
    rw [hregime_s, origin, hpt_s, hst_s]
  have count : retransmissionTimeouts a xs y ≤ retransmissionTimeouts a (xs ++ [e]) y := by
    by_cases current : earliestRtoPosition a xs = some y
    · by_cases timer : ∃ t, e = .timerExpired t
      · obtain ⟨t, rfl⟩ := timer
        rw [retransmissionTimeouts_snoc_timeout, current]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        split <;> omega
      · rw [retransmissionTimeouts_snoc_other a xs y e (fun t h => timer ⟨t, h⟩) hnt.2.1,
          oldest, current]
        simp
    · rw [retransmissionTimeouts_of_no_position a xs y current]
      exact Nat.zero_le _
  refine ⟨hth_s, hst_s, hpt_s, htx_s, fun th => ?_⟩
  induction th with
  | count n => unfold reached effectiveTransmissions; rw [hregime_s, hpt_s, htx_s]; exact id
  | elapsed ms => unfold reached; rw [clock]; exact id
  | timeouts n => simpa only [reached, decide_eq_true_eq] using
      (fun prior : n ≤ retransmissionTimeouts a xs y => prior.trans count)
  | timeoutsAndElapsed n ms =>
    simp only [reached, clock, Bool.and_eq_true, decide_eq_true_eq]
    exact fun ⟨prior, elapsed⟩ => ⟨prior.trans count, elapsed⟩
  | both left right hleft hright =>
    simp only [reached, Bool.and_eq_true]
    exact fun ⟨priorLeft, priorRight⟩ => ⟨hleft priorLeft, hright priorRight⟩

/-- Backoff entries preserve the selected stall, its clock and threshold settings. -/
def StallQuiet (e : Entry M) : Prop :=
  IsNonWireTxRx e ∧ (∀ t' r, e ≠ Entry.user t' (.setR2 r)) ∧
    (∀ t cause, e ≠ .wire (.closed t cause)) ∧ (∀ t pos syn, e ≠ .lowerDeferred t pos syn)

theorem stall_append (cfg : EndpointConfig) (a : Agreed) (y : UInt32) (now : Nat) :
    ∀ (ys xs : List (Entry M)), (∀ e ∈ ys, StallQuiet e) →
      outstanding (sndState a (proj xs)) y = true →
      thresholds cfg a (xs ++ ys) y = thresholds cfg a xs y ∧
      stalledSince a (xs ++ ys) y = stalledSince a xs y ∧
      probeTransmissions a (xs ++ ys) y = probeTransmissions a xs y ∧
      (∀ th, reached a xs y now th = true → reached a (xs ++ ys) y now th = true)
  | [], xs, _, _ => by simp
  | e :: ys, xs, h, hout => by
    obtain ⟨nonIO, noSetting, noClose, noDefer⟩ := h e (by simp)
    obtain ⟨h1, h2, h3, _, h5⟩ := stall_step cfg a y now xs e nonIO noSetting noClose noDefer hout
    have hout' : outstanding (sndState a (proj (xs ++ [e]))) y = true := by
      rw [TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a xs e (h e (by simp)).1]; exact hout
    obtain ⟨g1, g2, g3, g5⟩ := stall_append cfg a y now ys (xs ++ [e]) (fun x hx => h x (by simp [hx])) hout'
    rw [show xs ++ e :: ys = (xs ++ [e]) ++ ys by simp]
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, fun th hit => g5 th (h5 th hit)⟩

/-- Entries that keep the selected stall keep the probe clock of an outstanding
position (`rtoProbeSince`: the deferred origin and the probe count are kept). -/
theorem rtoProbeSince_append_quiet (a : Agreed) (y : UInt32) (ys xs : List (Entry M))
    (h : ∀ e ∈ ys, StallQuiet e) (hout : outstanding (sndState a (proj xs)) y = true) :
    rtoProbeSince a (xs ++ ys) y = rtoProbeSince a xs y :=
  TcpLayerTopInv.rtoProbeSince_append_keep a xs ys y
    (fun e he => ⟨(h e he).1.1, (h e he).1.2.1, (h e he).2.2.2, (h e he).2.2.1⟩)
    (stall_append TcpProtoSpec.HostCalls.tcpEndpointConfig a y 0 ys xs h hout).2.2.1

theorem sndState_take_append (a : Agreed) (tr ys : List (Entry M)) (hys : ∀ e ∈ ys, IsNonWireTxRx e)
    (l : Nat) (hl : tr.length ≤ l) :
    sndState a (proj ((tr ++ ys).take l)) = sndState a (proj tr) := by
  rw [List.take_append, List.take_of_length_le hl]
  exact sndState_append_nonTxRx a _ tr (fun e he => hys e (List.mem_of_mem_take he))

/-- A stall of `y` running to the end of the log still runs to the end after entries
that neither send nor receive. -/
theorem sameStall_append (a : Agreed) (tr ys : List (Entry M)) (y : UInt32) (k : Nat)
    (hys : ∀ e ∈ ys, IsNonWireTxRx e)
    (hss : sameStall a tr y k tr.length) :
    sameStall a (tr ++ ys) y k (tr ++ ys).length := by
  obtain ⟨hkj, hst, hrx⟩ := hss
  have hfull : sndState a (proj ((tr ++ ys).take (tr ++ ys).length)) = sndState a (proj tr) :=
    sndState_take_append a tr ys hys _ (by simp)
  have htrfull : sndState a (proj (tr.take tr.length)) = sndState a (proj tr) := by
    rw [List.take_length]
  refine ⟨by simp; omega, fun l hkl hlj => ?_, fun l r m hkl hlj hget => ?_⟩
  · rw [hfull]
    by_cases hle : l ≤ tr.length
    · rw [List.take_append_of_le_length hle]
      obtain ⟨h1, h2⟩ := hst l hkl hle
      rw [htrfull] at h2
      exact ⟨h1, h2⟩
    · rw [sndState_take_append a tr ys hys l (by omega)]
      obtain ⟨h1, _⟩ := hst tr.length (by omega) (le_refl _)
      rw [htrfull] at h1
      exact ⟨h1, rfl⟩
  · have hlt : l < tr.length := by
      by_contra hge
      rw [List.getElem?_append_right (by omega)] at hget
      have hm := List.mem_of_getElem? hget
      exact (hys _ hm).2.1 r m rfl
    rw [List.getElem?_append_left hlt] at hget
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    exact hrx l r m hkl hlt hget

/-! ## Causal avoidance accounting through the exact timeout suffix -/

/-- The expiry is the actual last trigger before its congestion record. -/
theorem caGrowth_after_timer (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    caGrowth a (tr ++ [.timerExpired t]) = false := by
  unfold caGrowth
  rw [lastTrigger_of_getLast (show (tr ++ [Entry.timerExpired t]).getLast? =
    some (.timerExpired t) by simp) (show (Entry.timerExpired t : Entry M).isReaction = false by rfl)]

theorem sum_range_zero_extension (n extra cutoff : Nat) (f g : Nat → Nat)
    (prefixEq : ∀ k, k < n → f k = g k)
    (tail : ∀ k, n ≤ k → k < n + extra → f k = 0) :
    (((List.range (n + extra)).filter (fun k => cutoff < k ∧ k ≤ n + extra - 1)).map f).sum =
      (((List.range n).filter (fun k => cutoff < k ∧ k ≤ n - 1)).map g).sum := by
  have bounded (count : Nat) :
      (List.range count).filter (fun k => decide (cutoff < k ∧ k ≤ count - 1)) =
        (List.range count).filter (fun k => decide (cutoff < k)) := by
    apply List.filter_congr
    intro k member
    have bound := List.mem_range.mp member
    apply decide_eq_decide.mpr
    omega
  rw [bounded (n + extra), bounded n]
  suffices all : ∀ m, (∀ k, n ≤ k → k < n + m → f k = 0) →
      (((List.range (n + m)).filter (fun k => decide (cutoff < k))).map f).sum =
        (((List.range n).filter (fun k => decide (cutoff < k))).map g).sum from all extra tail
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro k member
    exact prefixEq k (List.mem_range.mp (List.mem_filter.mp member).1)
  | succ m ih =>
    intro zeros
    rw [show n + (m + 1) = (n + m) + 1 by omega, List.range_succ,
      List.filter_append, List.map_append, List.sum_append,
      ih (fun k lower upper => zeros k lower (by omega))]
    have last := zeros (n + m) (by omega) (by omega)
    by_cases included : cutoff < n + m <;> simp [included, last]

/-- Adding records cannot lower the largest SMSS in the extended range. -/
theorem maxSmssInRange_append_ge (tr suffix : List (Entry M)) (i : Nat) :
    maxSmssInRange tr i (tr.length - 1) ≤
      maxSmssInRange (tr ++ suffix) i ((tr ++ suffix).length - 1) := by
  unfold maxSmssInRange
  rw [List.length_append, List.range_add, List.filter_append, List.filterMap_append,
    List.foldl_append]
  have filterEq :
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + suffix.length - 1)) =
        (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr
    intro k member
    have before := List.mem_range.mp member
    apply decide_eq_decide.mpr
    omega
  rw [filterEq]
  have grows (xs : List Nat) (initial : Nat) : initial ≤ xs.foldl max initial := by
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x rest =>
      rw [List.foldl_max_eq_max (by simp)]
      exact Nat.le_max_left _ _
  refine Nat.le_trans ?_ (grows _ _)
  apply Nat.le_of_eq
  congr 1
  apply List.filterMap_congr
  intro k member
  have before := List.mem_range.mp (List.mem_filter.mp member).1
  rw [List.getElem?_append_left before]

#print axioms maxSmssInRange_append_ge

#print axioms caGrowth_after_timer
#print axioms sum_range_zero_extension

/-! ## 7. LISTEN carried over a passive return (`listenCarried`) -/

theorem listenCarried_append (a : Agreed) :
    ∀ (es : List (Entry M)) (lg : List (Ev M)),
      phase a (proj (entries lg)) ≠ .start →
      (∀ e ∈ es, (∀ t c, e ≠ Entry.user t c) ∧
        (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))) →
      listenCarried a (lg ++ es.map Ev.entry) = listenCarried a lg
  | [], lg, _, _ => by simp
  | e :: es, lg, hns, h => by
    have h1 := TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart a lg e hns
      (h e (by simp)).1 (h e (by simp)).2
    have hns' : phase a (proj (entries (lg ++ [Ev.entry e]))) ≠ .start := by
      rw [TcpLayerTopTimersTickRfc.entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
      unfold proj
      simp only [List.filterMap_cons, List.filterMap_nil]
      cases he : e.event? with
      | none => simpa [proj] using hns
      | some ev =>
        rw [TcpLayerTopTimersTickShared.phase_snoc_nonTxRx a _ ev ((h e (by simp)).2 ev he)]
        simpa [proj] using hns
    rw [List.map_cons, show lg ++ Ev.entry e :: es.map Ev.entry = (lg ++ [Ev.entry e]) ++ es.map Ev.entry
      by simp, listenCarried_append a es (lg ++ [Ev.entry e]) hns'
        (fun x hx => h x (by simp [hx])), h1]

end

end TcpLayerTopTimersTickRtoRmiLog

namespace TcpLayerTopTimersTickRtoRmiLog

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls TcpLayerTopInv

#print axioms stall_append
#print axioms sameStall_append
#print axioms listenCarried_append

/-- A stall-quiet entry (no send or arrival, no R2 setting, no close, no first-send deferral)
keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_stallQuiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : StallQuiet e) : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  obtain ⟨⟨noTx, noRx, _, _⟩, _, noClose, noDefer⟩ := q
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | lowerDeferred t pos syn => exact absurd rfl (noDefer t pos syn)
  | sent x m => exact absurd rfl (noTx x m)
  | received r m => exact absurd rfl (noRx r m)
  | wire w =>
    cases w with
    | closed t c => exact absurd rfl (noClose t c)
    | _ => rfl
  | _ => rfl

/-- Stall-quiet entries keep a running R1 stall of an outstanding octet. -/
theorem sameR1Stall_append_stallQuiet (a : Agreed) :
    ∀ (tr ys : List (Entry Msg)) (y : UInt32) (k : Nat), (∀ e ∈ ys, StallQuiet e) →
      outstanding (sndState a (proj tr)) y = true →
      sameR1Stall a tr y k tr.length → sameR1Stall a (tr ++ ys) y k (tr ++ ys).length
  | tr, [], _, _, _, _, h => by simpa using h
  | tr, e :: ys, y, k, q, hout, h => by
    have qe := q e (by simp)
    have hsnd := TcpLayerTopTimersUserTimeout.proj_snoc_nonTxRx_sndState a tr e qe.1
    have one : sameR1Stall a (tr ++ [e]) y k (tr ++ [e]).length :=
      TcpLayerTopFrame.sameR1Stall_snoc_of_stall
        (sameStall_append a tr [e] y k (fun e' he' => by
          rw [List.mem_singleton] at he'; subst he'; exact qe.1))
        (fun r m he _ => qe.1.2.1 r m he)
        (by unfold earliestOutstanding; rw [hsnd])
        (deferredRtoOrigin_snoc_stallQuiet a tr e qe)
        (fun _ => (stall_append tcpEndpointConfig a y 0 [e] tr
          (fun e' he' => by rw [List.mem_singleton] at he'; subst he'; exact qe) hout).2.1)
        h
    have rest := sameR1Stall_append_stallQuiet a (tr ++ [e]) ys y k
      (fun e' he' => q e' (List.mem_cons_of_mem e he')) (by rw [hsnd]; exact hout) one
    simpa using rest

end TcpLayerTopTimersTickRtoRmiLog
