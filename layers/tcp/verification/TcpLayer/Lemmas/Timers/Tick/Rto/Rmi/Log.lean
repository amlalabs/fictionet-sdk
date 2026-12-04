import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Data.Proc.RetransObs
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Frame.Reads
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Close.Helpers
import TcpLayer.Lemmas.Row.Sack
/-! # Phase 4 (`TcpLayerTopTimersTickRtoRmiLog`): the endpoint log after an RTO backoff

An RTO backoff appends `rtoBackoffEntries t cong cr na rep` to a connection's endpoint
log: `.timerExpired t`, then (each optional) `.congestion t c`, `.wire (.cwndReduced t)`,
`.negativeAdvice t` and `.report t .excessiveRetransmission`. This module gives the
value, after those entries, of every endpoint-log function `RowMatchesInc` reads:
the application calls (`lastCall`, `sendStream`, ...) are unchanged, the
retransmission timeout resets the duplicate-ACK count and fast recovery and ends the
loss episode (RFC 5681 §3.1, §4.3), the RTO state is the one after the expiry
(RFC 6298 §5.5), and the stall of the oldest outstanding position is unchanged
(RFC 9293 §3.8.3).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRtoRmiQuiet (cwOpt)
open TcpLayerTopTimersUserTimeout (IsNonWireTxRx)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoRmiLog

section
variable {M : Type}

/-- The entries of an RTO backoff after its `.timerExpired`. -/
def backoffRest (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) : List (Entry M) :=
  (match cong with | some c => [Entry.congestion t c] | none => []) ++
  (if cr then [Entry.wire (Event.cwndReduced t)] else []) ++
  (if na then [Entry.negativeAdvice t] else []) ++
  (if rep then [Entry.report t .excessiveRetransmission] else [])

theorem rtoBackoffEntries_eq (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    (rtoBackoffEntries t cong cr na rep : List (Entry M)) =
      Entry.timerExpired t :: backoffRest t cong cr na rep := by
  cases cong <;> rfl

theorem append_backoff_eq (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    tr ++ rtoBackoffEntries t cong cr na rep = (tr ++ [Entry.timerExpired t]) ++ backoffRest t cong cr na rep := by
  rw [rtoBackoffEntries_eq, List.append_assoc]; rfl

/-- When the expiry does not represent a congestion loss, the timer,
advice and report entries preserve the CUBIC avoidance bounds. -/
theorem cubicCaBounds_quiet_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (na rep : Bool)
    (quiet : ((earliestOutstanding a (proj tr)).isSome && !zeroWindowRegime a (proj tr)) = false) :
    cubicCaBounds a (tr ++ rtoBackoffEntries t none false na rep) = cubicCaBounds a tr := by
  rw [append_backoff_eq]
  have timer : cubicCaBounds a (tr ++ [Entry.timerExpired t]) = cubicCaBounds a tr := by
    unfold cubicCaBounds
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [quiet]
  have negative (xs : List (Entry M)) :
      cubicCaBounds a (xs ++ [Entry.negativeAdvice t]) = cubicCaBounds a xs :=
    TcpLayerTopInv.cubicCaBounds_snoc_quiet _ _ _
      (fun _ _ impossible => by cases impossible)
      (fun _ _ impossible => by cases impossible)
      (fun _ impossible => by cases impossible)
  have reported (xs : List (Entry M)) :
      cubicCaBounds a (xs ++ [Entry.report t .excessiveRetransmission]) = cubicCaBounds a xs :=
    TcpLayerTopInv.cubicCaBounds_snoc_quiet _ _ _
      (fun _ _ impossible => by cases impossible)
      (fun _ _ impossible => by cases impossible)
      (fun _ impossible => by cases impossible)
  cases na <;> cases rep <;>
    simp only [backoffRest, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.append_nil, ← List.append_assoc, negative, reported, timer]

/-- The kinds of entry after the `.timerExpired` of an RTO backoff. -/
def RestKind (t : Nat) (e : Entry M) : Prop :=
  (∃ c, e = Entry.congestion t c) ∨ e = Entry.wire (Event.cwndReduced t) ∨
    e = Entry.negativeAdvice t ∨ e = Entry.report t .excessiveRetransmission

theorem restKind_of_mem {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (backoffRest t cong cr na rep : List (Entry M))) : RestKind t e := by
  unfold backoffRest at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · cases cong with
    | none => simp at h
    | some c => simp at h; exact Or.inl ⟨c, h⟩
  · cases cr <;> simp at h; exact Or.inr (Or.inl h)
  · cases na <;> simp at h; exact Or.inr (Or.inr (Or.inl h))
  · cases rep <;> simp at h; exact Or.inr (Or.inr (Or.inr h))

theorem mem_backoff {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M))) :
    e = Entry.timerExpired t ∨ RestKind t e := by
  rw [rtoBackoffEntries_eq, List.mem_cons] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (restKind_of_mem h)

theorem restKind_nonTxRx {t : Nat} {e : Entry M} (h : RestKind t e) : IsNonWireTxRx e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl <;>
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩

theorem timerExpired_nonTxRx (t : Nat) : IsNonWireTxRx (Entry.timerExpired t : Entry M) :=
  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h)⟩

theorem backoff_nonTxRx {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M))) : IsNonWireTxRx e := by
  rcases mem_backoff h with rfl | hk
  · exact timerExpired_nonTxRx t
  · exact restKind_nonTxRx hk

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

/-! ## 3. Application calls -/

theorem filterMap_backoff {β : Type} (g : Entry M → Option β) {t : Nat}
    {cong : Option CongestionVars} {cr na rep : Bool}
    (hte : g (Entry.timerExpired t) = none) (hr : ∀ e, RestKind t e → g e = none) :
    (rtoBackoffEntries t cong cr na rep : List (Entry M)).filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  rcases mem_backoff he with rfl | hk
  · exact hte
  · exact hr e hk

theorem filterMap_backoff_rev {β : Type} (g : Entry M → Option β) {t : Nat}
    {cong : Option CongestionVars} {cr na rep : Bool}
    (hte : g (Entry.timerExpired t) = none) (hr : ∀ e, RestKind t e → g e = none) :
    (rtoBackoffEntries t cong cr na rep : List (Entry M)).reverse.filterMap g = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  rw [List.mem_reverse] at he
  rcases mem_backoff he with rfl | hk
  · exact hte
  · exact hr e hk

theorem lastCall_backoff {α : Type} (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) (f : UserCall → Option α) :
    lastCall (tr ++ rtoBackoffEntries t cong cr na rep) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append,
    filterMap_backoff_rev _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl), List.nil_append]

theorem any_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) (g : Entry M → Bool)
    (hte : g (Entry.timerExpired t) = false) (hr : ∀ e, RestKind t e → g e = false) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any g = tr.any g := by
  rw [List.any_append]
  have h : (rtoBackoffEntries t cong cr na rep : List (Entry M)).any g = false := by
    rw [List.any_eq_false]
    intro e he
    rcases mem_backoff he with rfl | hk
    · simp [hte]
    · simp [hr e hk]
  rw [h, Bool.or_false]

theorem openCall_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any Entry.openCall = tr.any Entry.openCall :=
  any_backoff tr t cong cr na rep _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl)

theorem abortCall_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any Entry.abortCall = tr.any Entry.abortCall :=
  any_backoff tr t cong cr na rep _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl)

theorem closeCall_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    (tr ++ rtoBackoffEntries t cong cr na rep).any Entry.closeCall = tr.any Entry.closeCall :=
  any_backoff tr t cong cr na rep _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl)

theorem sendStream_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    sendStream (tr ++ rtoBackoffEntries t cong cr na rep) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append,
    filterMap_backoff _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl), List.append_nil]

theorem receivedStream_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    receivedStream (tr ++ rtoBackoffEntries t cong cr na rep) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append,
    filterMap_backoff _ rfl (by rintro e (⟨c, rfl⟩ | rfl | rfl | rfl) <;> rfl), List.append_nil]

theorem written_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    written (tr ++ rtoBackoffEntries t cong cr na rep) = written tr := by
  unfold written; rw [sendStream_backoff]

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

theorem backoff_noSent {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} :
    ∀ e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)), ∀ x m, e ≠ Entry.sent x m :=
  fun _ he x m => (backoff_nonTxRx he).1 x m

theorem sentNew_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    sentNew a (tr ++ rtoBackoffEntries t cong cr na rep) = sentNew a tr :=
  sentNew_append_noSent a _ tr backoff_noSent

theorem urgentEndOffset_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    urgentEndOffset (tr ++ rtoBackoffEntries t cong cr na rep) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [foldl_prefixes_append_inert]
  intro e he p acc
  rcases mem_backoff he with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

/-! ## 4. Congestion state (RFC 5681 §3.1, §4.3) -/

theorem congestionNow_backoff (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    congestionNow (tr ++ rtoBackoffEntries t cong cr na rep) =
      (match cong with | some c => some c | none => congestionNow tr) := by
  unfold congestionNow
  rw [rtoBackoffEntries_eq]
  cases cong <;> cases cr <;> cases na <;> cases rep <;>
    simp [backoffRest, List.reverse_append, List.filterMap_append]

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

theorem dupAcks_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    dupAcks a (tr ++ rtoBackoffEntries t cong cr na rep) = 0 := by
  rw [append_backoff_eq]
  exact dupAcks_after_timer a tr t _ (fun _ he => restKind_of_mem he)

theorem inRecovery_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    inRecovery a (tr ++ rtoBackoffEntries t cong cr na rep) = false := by
  rw [append_backoff_eq]
  unfold inRecovery
  have hrest : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), RestKind t e :=
    fun _ he => restKind_of_mem he
  refine foldl_prefixes_append_inv _ _ (fun r => r = false) _ _ ?_ ?_
  · show List.foldl _ false (prefixes (tr ++ [Entry.timerExpired t])) = false
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]; rfl
  · intro ys1 e ys2 hsplit acc hacc
    have hd : dupAcks a ((tr ++ [Entry.timerExpired t]) ++ ys1) = 0 :=
      dupAcks_after_timer a tr t ys1 (fun x hx => hrest x (sub_of_split hsplit x hx))
    rcases hrest e (mem_of_split hsplit) with ⟨c, rfl⟩ | rfl | rfl | rfl
    · show (acc || fastRetransmitRecord a ((tr ++ [Entry.timerExpired t]) ++ ys1)) = false
      cases fast : fastRetransmitRecord a ((tr ++ [Entry.timerExpired t]) ++ ys1) with
      | false => simp [hacc]
      | true =>
        have three := dupAcks_three_of_fastRetransmitRecord a fast
        rw [hd] at three
        omega
    · exact hacc
    · exact hacc
    · exact hacc

/-- The window of data before the episode the timeout ends (RFC 5681 §4.3). -/
def prevAfterTimeout (a : Agreed) (tr : List (Entry M)) : Option PrevLossWindow :=
  match (lossEpisode a tr).1 with
  | some ep => some (PrevLossWindow.mk ep.recover
      ((sndState a (proj tr)).nxt + UInt32.ofNat (max ep.flight 1)))
  | none => (lossEpisode a tr).2

theorem lossEpisode_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat) (cong : Option CongestionVars)
    (cr na rep : Bool) :
    lossEpisode a (tr ++ rtoBackoffEntries t cong cr na rep) = (none, prevAfterTimeout a tr) := by
  rw [append_backoff_eq]
  unfold lossEpisode
  rw [foldl_prefixes_append_inert]
  · rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · intro e he p acc
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

/-- The post-RTO recovery point after an RTO backoff: the timeout raises it
to SND.NXT when data is outstanding (RFC 6675 section 5.1); the entries after
it keep it. -/
theorem rtoRecoveryPoint_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    rtoRecoveryPoint a (tr ++ rtoBackoffEntries t cong cr na rep) =
      (if (earliestOutstanding a (proj tr)).isSome then
        match rtoRecoveryPoint a tr with
        | none => some (sndState a (proj tr)).nxt
        | some rp => some (if lt32 rp (sndState a (proj tr)).nxt then (sndState a (proj tr)).nxt
            else rp)
      else rtoRecoveryPoint a tr) := by
  rw [append_backoff_eq]
  unfold rtoRecoveryPoint
  rw [foldl_prefixes_append_inert]
  · rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · intro e he p acc
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

theorem rtoAfter_backoff (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    rtoAfter p a (tr ++ rtoBackoffEntries t cong cr na rep) = rtoAfter p a (tr ++ [Entry.timerExpired t]) := by
  rw [append_backoff_eq]
  unfold rtoAfter
  rw [foldl_prefixes_append_inert]
  intro e he q st
  have hk := restKind_of_mem he
  obtain ⟨cr', hcr⟩ := proj_snoc_rest hk q
  have hest : established a (proj (q ++ [e])) = established a (proj q) := by
    rw [hcr, TcpLayerTopTimersTickRtoRmiQuiet.established_cw]
  unfold rtoStep
  revert hest
  rcases hk with ⟨c, rfl⟩ | rfl | rfl | rfl <;> intro hest <;> dsimp only <;>
    simp only [hest, Bool.and_assoc, Bool.and_not_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]

theorem lastSend_backoff (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    lastSend p a (tr ++ rtoBackoffEntries t cong cr na rep) y = lastSend p a tr y := by
  unfold lastSend
  rw [foldl_prefixes_append_inert]
  intro e he q acc
  rcases mem_backoff he with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl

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

/-- The actual expiry starts timer recovery from the pre-timeout log. Its
congestion, reduction, advice and report entries keep that active bit. -/
theorem timerResentActive_backoff (a : Agreed) (tr : List (Entry M)) (y : UInt32)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    (timerResentPosition a (tr ++ rtoBackoffEntries t cong cr na rep) y).1 =
      let p := proj tr
      (earliestOutstanding a p).isSome && !zeroWindowRegime a p := by
  rw [rtoBackoffEntries_eq]
  change (timerResentPosition a (tr ++ ([.timerExpired t] ++ backoffRest t cong cr na rep)) y).1 = _
  rw [← List.append_assoc]
  unfold timerResentPosition
  rw [foldl_prefixes_append_inert]
  · change (timerResentPosition a (tr ++ [.timerExpired t]) y).1 = _
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_timerExpired]
  · intro e member before acc
    have all : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)) := by
      rw [rtoBackoffEntries_eq]
      exact List.mem_cons_of_mem _ member
    rcases mem_backoff all with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl
    · cases cong <;> cases cr <;> cases na <;> cases rep <;> simp [backoffRest] at member
    all_goals rfl

#print axioms timerResentActive_backoff

/-- An expiry can activate retransmission. Its timer and report events do not
record a resend at any outstanding position. -/
theorem timerResentPosition_backoff (a : Agreed) (tr : List (Entry M)) (y : UInt32)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    (timerResentPosition a (tr ++ rtoBackoffEntries t cong cr na rep) y).2 =
      (timerResentPosition a tr y).2 := by
  unfold timerResentPosition
  refine foldl_prefixes_append_inv _ _ (fun state : Bool × Bool => state.2 = _) _ _ rfl ?_
  intro before e after splitEntries state unchanged
  have present : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)) := by
    rw [splitEntries]
    exact List.mem_append_right _ List.mem_cons_self
  rcases mem_backoff present with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> exact unchanged

theorem resentByTimer_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    resentByTimer a (tr ++ rtoBackoffEntries t cong cr na rep) = resentByTimer a tr := by
  have sameOldest : earliestOutstanding a (proj (tr ++ rtoBackoffEntries t cong cr na rep)) =
      earliestOutstanding a (proj tr) := by
    rw [TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff]
    simp only [earliestOutstanding, TcpLayerTopTimersTickRtoRmiQuiet.sndState_cw]
  unfold resentByTimer
  rw [sameOldest]
  split
  · rfl
  · exact timerResentPosition_backoff a tr _ t cong cr na rep

#print axioms timerResentPosition_backoff
#print axioms resentByTimer_backoff

/-! ## 5. ECN: the reduction is in this window (RFC 3168 §6.1.2) -/

theorem ite_some_of {β : Type} (b : Bool) (S : β) (acc : Option β) (h : acc = some S) :
    (if b = true then some S else acc) = some S := by
  cases b <;> simp [h]

/-- An expiry's backoff entries put the last reduction at the data sent
before it (the expiry is a reduction, RFC 5681 section 3.1, and the entries
after it send nothing). -/
theorem lastReductionOffset_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    lastReductionOffset a (tr ++ rtoBackoffEntries t cong cr na rep) =
      some (sentNew a tr) := by
  rw [append_backoff_eq]
  unfold lastReductionOffset
  have hrest : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), RestKind t e :=
    fun _ he => restKind_of_mem he
  refine foldl_prefixes_append_inv _ _ (fun o => o = some (sentNew a tr)) _ _ ?_ ?_
  · show List.foldl _ none (prefixes (tr ++ [Entry.timerExpired t])) = some (sentNew a tr)
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]; rfl
  · intro ys1 e ys2 hsplit acc hacc
    have hsn : sentNew a ((tr ++ [Entry.timerExpired t]) ++ ys1) = sentNew a tr := by
      rw [sentNew_append_noSent a ys1 _ (fun x hx => (restKind_nonTxRx
        (hrest x (sub_of_split hsplit x hx))).1)]
      exact sentNew_append_noSent a [Entry.timerExpired t] tr
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact fun _ _ h => by cases h)
    rcases hrest e (mem_of_split hsplit) with ⟨c, rfl⟩ | rfl | rfl | rfl
    · dsimp only
      rw [hsn]
      split
      · exact ite_some_of _ _ _ hacc
      · exact hacc
    · dsimp only
      split
      · exact congrArg some hsn
      · exact hacc
    · exact hacc
    · exact hacc

theorem reducedThisWindow_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    reducedThisWindow a (tr ++ rtoBackoffEntries t cong cr na rep) = true := by
  unfold reducedThisWindow
  rw [lastReductionOffset_backoff, sentNew_backoff]
  simp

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

theorem stallQuiet_of_backoff {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} {e : Entry M}
    (h : e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M))) : StallQuiet e := by
  refine ⟨backoff_nonTxRx h, fun _ _ he => ?_, fun _ _ he => ?_, fun _ _ _ he => ?_⟩
  all_goals
    rcases mem_backoff h with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> cases he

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
    (fun e he => ⟨(h e he).1.2.1, (h e he).2.2.2, (h e he).2.2.1⟩)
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

/-- A report appended at the timer records the same outstanding position
whose stall had reached the delivery threshold. -/
theorem report_stall_backoff (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (y : UInt32) (t : Nat) (cong : Option CongestionVars) (cr na : Bool)
    (out : outstanding (sndState a (proj tr)) y = true)
    (hit : reached a tr y t (thresholds cfg a tr y).1 = true) :
    let after := tr ++ rtoBackoffEntries t cong cr na true
    ∃ k, sameStall a after y k after.length ∧
      reached a (after.take k) y t (thresholds cfg a (after.take k) y).1 = true ∧
      after[k]? = some (.report t .excessiveRetransmission) := by
  dsimp only
  let suffix : List (Entry M) := rtoBackoffEntries t cong cr na false
  let before := tr ++ suffix
  let report : Entry M := .report t .excessiveRetransmission
  have split : tr ++ rtoBackoffEntries t cong cr na true = before ++ [report] := by
    simp [before, suffix, report, rtoBackoffEntries_eq, backoffRest, List.append_assoc]
  rw [split]
  have takeBefore : (before ++ [report]).take before.length = before := List.take_left' rfl
  have entry : (before ++ [report])[before.length]? = some report := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have quiet : ∀ e ∈ suffix, StallQuiet e := fun _ mem => stallQuiet_of_backoff mem
  have unchanged : sndState a (proj before) = sndState a (proj tr) :=
    sndState_append_nonTxRx a suffix tr (fun e mem => (quiet e mem).1)
  have sndReport : sndState a (proj (before ++ [report])) = sndState a (proj before) := by
    apply sndState_append_nonTxRx
    intro e mem
    rw [List.mem_singleton] at mem
    subst e
    have inBackoff : report ∈ (rtoBackoffEntries t cong cr na true : List (Entry M)) := by
      rw [rtoBackoffEntries_eq]
      simp [backoffRest, report]
    exact backoff_nonTxRx inBackoff
  obtain ⟨threshold, _, _, reaches⟩ := stall_append cfg a y t suffix tr quiet out
  refine ⟨before.length, ⟨by simp, ?_, ?_⟩, ?_, entry⟩
  · intro l hlo hhi
    have length : (before ++ [report]).length = before.length + 1 := by simp
    rw [List.take_length, sndReport]
    by_cases atReport : l = before.length
    · rw [atReport, takeBefore, unchanged]
      exact ⟨out, rfl⟩
    · have atEnd : l = (before ++ [report]).length := by omega
      rw [atEnd, List.take_length, sndReport, unchanged]
      exact ⟨out, rfl⟩
  · intro l rx more hlo hhi received _ _
    have atReport : l = before.length := by
      simp only [List.length_append, List.length_singleton] at hhi
      omega
    rw [atReport, entry] at received
    change some (Entry.report t .excessiveRetransmission) = some (.received rx more) at received
    cases received
  · rw [takeBefore]
    change reached a (tr ++ suffix) y t (thresholds cfg a (tr ++ suffix) y).1 = true
    rw [threshold]
    exact reaches _ hit

/-! ## Causal avoidance accounting through the exact timeout suffix -/

/-- The expiry is the actual last trigger before its congestion record. -/
theorem caGrowth_after_timer (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    caGrowth a (tr ++ [.timerExpired t]) = false := by
  unfold caGrowth
  rw [lastTrigger_of_getLast (show (tr ++ [Entry.timerExpired t]).getLast? =
    some (.timerExpired t) by simp) (show (Entry.timerExpired t : Entry M).isReaction = false by rfl)]

private theorem sum_range_zero_extension (n extra cutoff : Nat) (f g : Nat → Nat)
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

/-- Appending an entry whose actual causal contribution is zero preserves
exactly the inclusive avoidance sum used by the row invariant. -/
theorem avoidance_sum_snoc_zero (a : Agreed) (tr : List (Entry M)) (e : Entry M) (i : Nat)
    (zero : (match e, congestionNow tr with
      | .congestion _ c, some pc =>
        if cubicOn tr = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a tr = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0) = 0) :
    (let after := tr ++ [e]
     (((List.range after.length).filter (fun k => i < k ∧ k ≤ after.length - 1)).map fun k =>
       match after[k]?, congestionNow (after.take k) with
       | some (.congestion _ c), some pc =>
         if cubicOn (after.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (after.take k) = true
         then c.cwnd - pc.cwnd else 0
       | _, _ => 0).sum) =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (tr.take k) = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum := by
  dsimp only
  simp only [List.length_append, List.length_singleton]
  apply sum_range_zero_extension
  · intro k before
    rw [List.getElem?_append_left before, List.take_append_of_le_length (Nat.le_of_lt before)]
  · intro k lower upper
    have same : k = tr.length := by omega
    subst k
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.take_left' rfl]
    cases e <;> cases pc : congestionNow tr <;> simp_all only [pc]

/-- The exact runtime timeout suffix contributes no new causal growth,
including its optional congestion record and all bookkeeping entries. -/
theorem avoidance_sum_backoff (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) (i : Nat) :
    (let after : List (Entry M) := tr ++ rtoBackoffEntries t cong cr na rep
     (((List.range after.length).filter (fun k => i < k ∧ k ≤ after.length - 1)).map fun k =>
       match after[k]?, congestionNow (after.take k) with
       | some (.congestion _ c), some pc =>
         if cubicOn (after.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (after.take k) = true
         then c.cwnd - pc.cwnd else 0
       | _, _ => 0).sum) =
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (tr.take k) = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum := by
  let total (q : List (Entry M)) :=
    (((List.range q.length).filter (fun k => i < k ∧ k ≤ q.length - 1)).map fun k =>
      match q[k]?, congestionNow (q.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (q.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (q.take k) = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum
  let first := tr ++ [Entry.timerExpired t]
  let second := first ++ (match cong with | some c => [Entry.congestion t c] | none => [])
  let third := second ++ (if cr then [Entry.wire (.cwndReduced t)] else [])
  let fourth := third ++ (if na then [Entry.negativeAdvice t] else [])
  let fifth := fourth ++ (if rep then [Entry.report t .excessiveRetransmission] else [])
  have timer : total first = total tr := avoidance_sum_snoc_zero a tr _ i rfl
  have congestion : total second = total first := by
    cases cong with
    | none => exact congrArg total (List.append_nil first)
    | some c =>
      apply avoidance_sum_snoc_zero
      cases pc : congestionNow first <;> simp [first, pc, caGrowth_after_timer]
  have reduced : total third = total second := by
    cases cr with
    | false => exact congrArg total (List.append_nil second)
    | true => exact avoidance_sum_snoc_zero a second _ i rfl
  have advice : total fourth = total third := by
    cases na with
    | false => exact congrArg total (List.append_nil third)
    | true => exact avoidance_sum_snoc_zero a third _ i rfl
  have report : total fifth = total fourth := by
    cases rep with
    | false => exact congrArg total (List.append_nil fourth)
    | true => exact avoidance_sum_snoc_zero a fourth _ i rfl
  have full : tr ++ rtoBackoffEntries t cong cr na rep = fifth := by
    rw [append_backoff_eq]
    simp only [fifth, fourth, third, second, first, backoffRest, List.append_assoc]
  change total (tr ++ rtoBackoffEntries t cong cr na rep) = total tr
  rw [full, report, advice, reduced, congestion, timer]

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

/-- The actual timeout suffix preserves the existing avoidance budget through
all recovery states. -/
theorem rowAvoidanceHistory_backoff {B E : Type}
    (row after : fictionet_layer_tcp.conn.Conn B E) (inc : Inc TcpLayerTopInv.Msg)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (history : TcpLayerTopInv.rowAvoidanceHistory row inc)
    (una : after.send.una = row.send.una)
    (maximum : after.send.max = row.send.max)
    (round : after.congestion.round_end = row.congestion.round_end) :
    TcpLayerTopInv.rowAvoidanceHistory after
      (TcpLayerTopFrame.Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  unfold TcpLayerTopInv.rowAvoidanceHistory at history ⊢
  simp only [TcpLayerTopFrame.appendOwn_agreed, TcpLayerTopFrame.appendOwn_entries, entries_map_entry]
  intro i tx more within sent stream y lower upper occupied hstay
  have oldIndex : i < (entries inc.log).length := by
    by_contra notBefore
    have inSuffix : (rtoBackoffEntries (M := TcpLayerTopInv.Msg) t cong cr na rep)[i - (entries inc.log).length]? =
        some (.sent tx more) := by
      rwa [List.getElem?_append_right (by omega)] at sent
    exact backoff_noSent _ (List.mem_of_getElem? inSuffix) tx more rfl
  have oldSent : (entries inc.log)[i]? = some (.sent tx more) := by
    rwa [List.getElem?_append_left oldIndex] at sent
  have oldStream : streamSend inc.agreed (proj ((entries inc.log).take i)) tx.seg = true := by
    simpa only [List.take_append_of_le_length (Nat.le_of_lt oldIndex)] using stream
  rw [una] at lower
  rw [maximum] at upper
  have bound := history i tx more oldIndex oldSent oldStream y lower upper occupied (TcpLayerTopInv.stay_of_prefix (by simp) hstay)
  have sums := avoidance_sum_backoff inc.agreed (entries inc.log) t cong cr na rep i
  dsimp only at sums bound ⊢
  constructor
  · intro beyond
    have oldBeyond : row.congestion.round_end.val ≤ y := by rwa [round] at beyond
    refine Eq.trans ?_ (bound.1 oldBeyond)
    -- Compare the actual row matcher pointwise with the generic sum.
    convert sums using 1 <;>
      (congr 1
       apply List.map_congr_left
       intro k member
       clear bound sums history stream occupied oldSent oldStream within sent
       split <;> split <;> simp_all)
  · intro before
    have oldBefore : y < row.congestion.round_end.val := by rwa [round] at before
    refine Nat.le_trans ?_ ((bound.2 oldBefore).trans
      (maxSmssInRange_append_ge (entries inc.log) (rtoBackoffEntries t cong cr na rep) i))
    apply Nat.le_of_eq
    convert sums using 1 <;>
      (congr 1
       apply List.map_congr_left
       intro k member
       clear bound sums history stream occupied oldSent oldStream within sent
       split <;> split <;> simp_all)

#print axioms rowAvoidanceHistory_backoff

#print axioms maxSmssInRange_append_ge

#print axioms avoidance_sum_snoc_zero
#print axioms avoidance_sum_backoff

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

theorem backoff_listenQuiet {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool} :
    ∀ e ∈ (rtoBackoffEntries t cong cr na rep : List (Entry M)),
      (∀ t c, e ≠ Entry.user t c) ∧
        (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) := by
  intro e he
  refine ⟨fun t' c h => ?_, fun ev hev => ?_⟩
  · rcases mem_backoff he with rfl | ⟨c', rfl⟩ | rfl | rfl | rfl <;> cases h
  · rcases mem_backoff he with rfl | ⟨c', rfl⟩ | rfl | rfl | rfl <;> simp [Entry.event?] at hev
    subst hev
    constructor
    · intro x hx; cases hx
    · intro r hr; cases hr

end

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls TcpLayerTopInv

/-- The actual backoff frame preserves recoverability in the current host
form, including its existing deferred ACK credit. -/
theorem onTime_backoff_of_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {i : Usize}
    {before after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc next : Inc Msg} {reduced : Bool}
    (relation : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (post : TcpTopRel mem laws config key s' (l ++ es) h)
    (postReads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs')
    (postRows : RowsInv mem laws config key s' cs' (l ++ es))
    (step : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l es s.clock.val i before after init inc next)
    (clock : s'.clock = s.clock)
    (live : before.state ≠ .Closed) (state : after.state = before.state)
    (logged : next.proto = cwOpt reduced s.clock.val inc.proto)
    (atNow : (tcpHostForm config.receive_bytes key).At s.clock.val es)
    (own : ∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e)
    (noUnmatched : ∀ e ∈ es, ∀ t feedback, e ≠ .unmatchedIcmp t feedback) :
    (tcpHostForm config.receive_bytes key).At s.clock.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es s.clock.val s.clock.val := by
  have extension : ∃ ext : List Event, next.proto = inc.proto ++ ext ∧
      (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
      (∀ e ∈ ext, e.time = s.clock.val) := by
    cases reduced with
    | false => exact ⟨[], by simpa only [cwOpt, List.append_nil] using logged, by simp, by simp⟩
    | true =>
      refine ⟨[.cwndReduced s.clock.val], by simpa only [cwOpt] using logged, ?_, ?_⟩
      · intro e member rx eq
        obtain rfl := List.mem_singleton.mp member
        cases eq
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        rfl
  obtain ⟨ext, protocol, noRx, timed⟩ := extension
  have postSlot := TcpLayerTopFrameHost.slot_at step
  have postLive : after.state ≠ .Closed := fun closed => live (state.symm.trans closed)
  have last := TcpLayerTopFrameHost.getLast_at step
  have matched := TcpLayerTopFrameHost.match_of_last postRows postSlot postLive last
  have owned : ActiveRowOwns mem laws s' (l ++ es) (slotRecordId i before) next := by
    refine ⟨i, after, postSlot, postLive, TcpLayerTopFrameHost.recordId_eq step, ?_⟩
    rw [← TcpLayerTopFrameHost.recordId_eq step]
    exact matched
  refine ⟨atNow, own, ?_⟩
  apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step relation.clock_inv reads rows
    post.clock_inv post.host_queue postReads postRows (le_refl _) (by rw [clock])
    (TcpLayerTopFrameHost.active_before step live) step.cs_nm step.cs'_nm step.cs'_other
    (fun n named => (TcpLayerTopFrameHost.names_after step n).mp named) step.agreed_eq ?_
    (Or.inl ⟨⟨ext, protocol, noRx, timed⟩, owned⟩) noUnmatched
  intro j row current active
  rcases TcpLayerTopFrameHost.active_after step rows j row current active with
    ⟨rfl, rfl, rfl⟩ | ⟨other, previous⟩
  · exact Or.inl ⟨rfl, rfl, ⟨ext, protocol, noRx⟩, TcpLayerTopFrameHost.recordId_eq step⟩
  · exact Or.inr ⟨other, TcpLayerTopFrameHost.other_id_ne j row other, previous⟩

#print axioms onTime_backoff_of_step

#print axioms lastCall_backoff
#print axioms congestionNow_backoff
#print axioms inRecovery_backoff
#print axioms lossEpisode_backoff
#print axioms rtoAfter_backoff
#print axioms reducedThisWindow_backoff
#print axioms stall_append
#print axioms sameStall_append
#print axioms report_stall_backoff
#print axioms listenCarried_append

/-- An RTO backoff empties the SACK history (RFC 2018 section 5.1: the
`.timerExpired` clears it, and the entries after it are no arrival). -/
theorem sackedBlocks_rtoBackoff {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    sackedBlocksSinceRto a (tr ++ rtoBackoffEntries t cong cr na rep) = [] := by
  have hq : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), ∀ t', e ≠ .timerExpired t' := by
    intro e he t' h
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> cases h
  have hr : ∀ e ∈ (backoffRest t cong cr na rep : List (Entry M)), ∀ x m,
      e = .received x m → x.d.action ≠ .process := by
    intro e he x m h
    rcases restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> cases h
  rw [append_backoff_eq, TcpLayerTopRowSack.sackedBlocks_append a _ _ hq hr,
    TcpLayerTopRowSack.sackedBlocks_timeout]

#print axioms sackedBlocks_rtoBackoff


/-- A stall-quiet entry (no send or arrival, no R2 setting, no close, no first-send deferral)
keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_stallQuiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : StallQuiet e) : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  obtain ⟨⟨_, noRx, _, _⟩, _, noClose, noDefer⟩ := q
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | lowerDeferred t pos syn => exact absurd rfl (noDefer t pos syn)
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
