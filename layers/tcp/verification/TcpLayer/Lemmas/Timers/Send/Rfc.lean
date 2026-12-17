import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

/-! # Phase 4 pure-RFC `.sent` snoc lemmas (`TcpLayerTopTimersSendRfc`)

Pure `TcpProtoSpec` state-transition equations, `AckCountOk` credit invariant,
per-ms `TsClockOk` criterion, `ValidTraceUntimed` snoc theorem, and
`EndpointTraceUntimed` + `NoPendingEndpointObligations` preservation for
appending a transmitted segment `Entry.sent x m` (shared by `emit` and `unsent`
on `Prepared.Row`).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc timesOk_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersSendRfc

/-! ## 1. Protocol-level `.sent x` step equations -/

theorem rxs_snoc_sent (p : List Event) (x : Tx) :
    rxs (p ++ [.sent x]) = rxs p := by
  simp [rxs, List.filterMap_append, Event.rx?]

theorem txs_snoc_sent (p : List Event) (x : Tx) :
    txs (p ++ [.sent x]) = txs p ++ [x] := by
  simp [txs, List.filterMap_append, Event.tx?]

theorem peerSyn_snoc_sent (p : List Event) (x : Tx) :
    peerSyn (p ++ [.sent x]) = peerSyn p := by
  unfold peerSyn; rw [rxs_snoc_sent]

theorem peerSyns_snoc_sent (p : List Event) (x : Tx) :
    peerSyns (p ++ [.sent x]) = peerSyns p := by
  unfold peerSyns
  rw [rxs_snoc_sent, withPrefix_snoc]
  have hfs : ∀ (f : List Event × Event → Option Segment), f (p, Event.sent x) = none →
      (withPrefix p ++ [(p, Event.sent x)]).findSome? f = (withPrefix p).findSome? f := fun f hf => by
    rw [List.findSome?_append]
    cases (withPrefix p).findSome? f <;> simp [hf]
  dsimp only
  rw [hfs _ rfl]

theorem ourSyns_snoc_sent (p : List Event) (x : Tx) :
    ourSyns (p ++ [.sent x]) = ourSyns p ++ (if x.seg.isSyn then [x.seg] else []) := by
  unfold ourSyns
  rw [txs_snoc_sent, List.map_append, List.filter_append]
  cases h : x.seg.isSyn <;> simp [List.filter_cons, h]

theorem sndState_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    sndState a (p ++ [.sent x]) = sndStep a (sndState a p) (p, .sent x) := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sndState_synAcked_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    (sndState a (p ++ [.sent x])).synAcked = (sndState a p).synAcked := by
  rw [sndState_snoc_sent]
  unfold sndStep
  dsimp only
  split
  · rfl
  · cases (sndState a p).iss with
    | none => cases x.seg.isSyn <;> rfl
    | some _ => rfl

theorem established_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    established a (p ++ [.sent x]) = established a p := by
  unfold established
  rw [peerSyn_snoc_sent, sndState_synAcked_snoc_sent]

theorem receiveState_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    receiveState a (p ++ [.sent x]) =
      (receiveState a p).map fun q =>
        { q with queued := q.queued.filter (fun y => x.loc.held y || q.fin == some y) } := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem receiveState_snoc_sent_eq (a : Agreed) (p : List Event) (x : Tx)
    (hheld : ∀ q, receiveState a p = some q → ∀ y ∈ q.queued, x.loc.held y = true) :
    receiveState a (p ++ [.sent x]) = receiveState a p := by
  rw [receiveState_snoc_sent]
  cases hrs : receiveState a p with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.some.injEq]
    have hfilt : q.queued.filter (fun y => x.loc.held y || q.fin == some y) = q.queued :=
      List.filter_eq_self.mpr (fun y hy => by rw [hheld q hrs y hy]; rfl)
    rw [hfilt]

theorem owedReplies_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    owedReplies a (p ++ [.sent x]) = owedStep a (owedReplies a p) (p, .sent x) := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ended_snoc_sent (p : List Event) (x : Tx) :
    ended (p ++ [.sent x]) = (ended p || awaitingRstClose p) := by
  unfold ended
  rw [withPrefix_snoc, List.any_append]
  simp

theorem pendingAbort_snoc_sent_nonRst (a : Agreed) (p : List Event) (x : Tx)
    (hnrst : x.seg.header.flags.rst = false) :
    pendingAbort a (p ++ [.sent x]) = false := by
  unfold pendingAbort
  simp [hnrst]

theorem tsState_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    tsState a (p ++ [.sent x]) = (tsState a p).map (fun c => tsAfterSend c x) := by
  unfold tsState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem eceOn_snoc_sent (p : List Event) (x : Tx) :
    eceOn (p ++ [.sent x]) = eceOn p := by
  unfold eceOn; rw [rxs_snoc_sent]

theorem ectEver_snoc_sent (p : List Event) (x : Tx) :
    ectEver (p ++ [.sent x]) = (ectEver p || x.ect) := by
  unfold ectEver; rw [txs_snoc_sent, List.any_append]; simp

theorem cwrPending_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    cwrPending a (p ++ [.sent x]) =
      if !x.seg.header.flags.syn && newData a p x.seg && !isProbe a p x.seg then false
      else cwrPending a p := by
  unfold cwrPending
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ourFinSeq_snoc_sent (p : List Event) (x : Tx) :
    ourFinSeq (p ++ [.sent x]) =
      (ourFinSeq p).or (if x.seg.header.flags.fin && !x.seg.header.flags.rst then some (finSeqOf x.seg) else none) := by
  unfold ourFinSeq
  rw [txs_snoc_sent, List.find?_append]
  cases hfind : (txs p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
  | some t => simp
  | none =>
    simp only [Option.map_none, Option.none_or]
    cases hf : (x.seg.header.flags.fin && !x.seg.header.flags.rst) <;> simp [hf]

theorem sentAcks_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    sentAcks a (p ++ [.sent x]) =
      if x.seg.header.flags.ack && !x.seg.header.flags.rst then
        (sentAcks a p).filterMap (remainingWindow x.seg.header.ack) ++
          [(x.seg.header.ack,
            if x.seg.isSyn then x.seg.header.window.toNat
            else x.seg.header.window.toNat * 2 ^ rcvShiftNow a p)]
      else sentAcks a p := by
  unfold sentAcks
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem acksSpent_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    acksSpent a (p ++ [.sent x]) =
      acksSpent a p + if bareAck a p x.seg && !windowUpdate a p x.seg then 1 else 0 := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases h : (bareAck a p x.seg && !windowUpdate a p x.seg) <;> simp [h]

theorem ackAllowance_snoc_sent (a : Agreed) (p : List Event) (x : Tx) :
    ackAllowance a (p ++ [.sent x]) =
      let st := ackAllowance a p
      if bareAck a p x.seg then
        if 0 < st.1 then (st.1 - 1, true) else (0, true)
      else if x.seg.header.flags.ack && !x.seg.header.flags.rst && !x.seg.header.flags.syn &&
          !keepAliveForm (sndState a p) x.seg then
        (0, true)
      else st := by
  unfold ackAllowance
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## 2. `acksSpent + ackAllowance.1 ≤ (rxs p).length` credit invariant -/

/-- Across ANY protocol event log `p` satisfying `AckCountOk`, the non-window-update
bare ACKs spent so far plus the remaining unused burst allowance never exceed the
number of received segments. -/
theorem acksSpent_add_ackAllowance_le_rxs (a : Agreed) (p : List Event)
    (hok : AckCountOk a p) :
    acksSpent a p + (ackAllowance a p).1 ≤ (rxs p).length := by
  induction p using List.reverseRecOn with
  | nil => simp [acksSpent, ackAllowance, rxs, withPrefix, withPrefixAux]
  | append_singleton init e ih =>
    have hok_init : AckCountOk a init := by
      refine ⟨fun n => ?_, fun pe hpe => hok.2 pe (by rw [withPrefix_snoc]; exact List.mem_append_left _ hpe)⟩
      have h1 := hok.1 (min n init.length)
      rw [List.take_append_of_le_length (Nat.min_le_right _ _)] at h1
      have h2 : init.take (min n init.length) = init.take n := by
        by_cases hn : n ≤ init.length
        · rw [Nat.min_eq_left hn]
        · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
      rwa [h2] at h1
    have ih' := ih hok_init
    cases e with
    | received r =>
      have hs : acksSpent a (init ++ [.received r]) = acksSpent a init := by
        unfold acksSpent
        rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]
        simp
      have ha : ackAllowance a (init ++ [.received r]) =
          if r.replyWithheld then ackAllowance a init
          else if (ackAllowance a init).2 then (1, false)
          else ((ackAllowance a init).1 + 1, false) := by
        unfold ackAllowance
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hr : (rxs (init ++ [.received r])).length = (rxs init).length + 1 := by
        simp [rxs, List.filterMap_append, Event.rx?]
      rw [hs, ha, hr]
      cases r.replyWithheld <;> cases (ackAllowance a init).2 <;>
        simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    | sent x =>
      have hallow_x : bareAck a init x.seg = true → windowUpdate a init x.seg = false →
          0 < (ackAllowance a init).1 :=
        hok.2 (init, .sent x) (by rw [withPrefix_snoc]; simp)
      rw [acksSpent_snoc_sent, ackAllowance_snoc_sent, rxs_snoc_sent]
      dsimp only
      by_cases hba : bareAck a init x.seg = true
      · rw [hba]
        cases hwu : windowUpdate a init x.seg with
        | true =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          split <;> dsimp only <;> omega
        | false =>
          have hpos := hallow_x hba hwu
          simp only [Bool.not_false, Bool.and_true, ↓reduceIte, hpos]
          omega
      · have hbf : bareAck a init x.seg = false := Bool.eq_false_iff.mpr hba
        rw [hbf]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split <;> omega
    | closed t c =>
      have hs : acksSpent a (init ++ [.closed t c]) = acksSpent a init := by
        unfold acksSpent; rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]; simp
      have ha : ackAllowance a (init ++ [.closed t c]) = ackAllowance a init := by
        unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hr : rxs (init ++ [.closed t c]) = rxs init := by simp [rxs, List.filterMap_append, Event.rx?]
      rw [hs, ha, hr]; exact ih'
    | cwndReduced t =>
      have hs : acksSpent a (init ++ [.cwndReduced t]) = acksSpent a init := by
        unfold acksSpent; rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]; simp
      have ha : ackAllowance a (init ++ [.cwndReduced t]) = ackAllowance a init := by
        unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hr : rxs (init ++ [.cwndReduced t]) = rxs init := by simp [rxs, List.filterMap_append, Event.rx?]
      rw [hs, ha, hr]; exact ih'
    | pathMtuReduced t n =>
      have hs : acksSpent a (init ++ [.pathMtuReduced t n]) = acksSpent a init := by
        unfold acksSpent; rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]; simp
      have ha : ackAllowance a (init ++ [.pathMtuReduced t n]) = ackAllowance a init := by
        unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hr : rxs (init ++ [.pathMtuReduced t n]) = rxs init := by simp [rxs, List.filterMap_append, Event.rx?]
      rw [hs, ha, hr]; exact ih'
    | pathMtuConfirmed t n =>
      have hs : acksSpent a (init ++ [.pathMtuConfirmed t n]) = acksSpent a init := by
        unfold acksSpent; rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]; simp
      have ha : ackAllowance a (init ++ [.pathMtuConfirmed t n]) = ackAllowance a init := by
        unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hr : rxs (init ++ [.pathMtuConfirmed t n]) = rxs init := by simp [rxs, List.filterMap_append, Event.rx?]
      rw [hs, ha, hr]; exact ih'
    | pathProbeRequested t s n =>
      have hs : acksSpent a (init ++ [.pathProbeRequested t s n]) = acksSpent a init := by
        unfold acksSpent; rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]; simp
      have ha : ackAllowance a (init ++ [.pathProbeRequested t s n]) = ackAllowance a init := by
        unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hr : rxs (init ++ [.pathProbeRequested t s n]) = rxs init := by simp [rxs, List.filterMap_append, Event.rx?]
      rw [hs, ha, hr]; exact ih'
    | closeRequested t =>
      have hs : acksSpent a (init ++ [.closeRequested t]) = acksSpent a init := by
        unfold acksSpent; rw [withPrefix_snoc, List.filter_append, List.filter_cons, List.filter_nil]; simp
      have ha : ackAllowance a (init ++ [.closeRequested t]) = ackAllowance a init := by
        unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hr : rxs (init ++ [.closeRequested t]) = rxs init := by simp [rxs, List.filterMap_append, Event.rx?]
      rw [hs, ha, hr]; exact ih'

/-! ## 3. Per-millisecond `TsClockOk` criterion (RFC 7323 §5.4) -/

/-- Total payload bytes sent at exact millisecond `t` in protocol log `p`. -/
def bytesAt (p : List Event) (t : Nat) : Nat :=
  (((txs p).filter (fun x => x.t == t)).map (·.seg.data.length)).sum

private theorem bytesSent_eq_sum_range (p : List Event) (t : Nat) :
    bytesSent p t = ((List.range (t + 1)).map (bytesAt p)).sum := by
  have hgen : ∀ (xs : List Tx),
      ((xs.filter (fun x => decide (x.t ≤ t))).map (·.seg.data.length)).sum =
        ((List.range (t + 1)).map (fun k => ((xs.filter (fun x => x.t == k)).map (·.seg.data.length)).sum)).sum := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.filter_nil, List.map_nil, List.sum_nil]
      symm
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
      rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      have hmap : ∀ (k : Nat),
          (((if (x.t == k) = true then x :: xs.filter (fun y => y.t == k) else xs.filter (fun y => y.t == k)).map
            (·.seg.data.length)).sum) =
          (if x.t = k then x.seg.data.length else 0) +
            ((xs.filter (fun y => y.t == k)).map (·.seg.data.length)).sum := by
        intro k
        by_cases hxk : x.t = k
        · subst hxk; simp
        · have hb : (x.t == k) = false := beq_false_of_ne hxk
          simp [hb, hxk]
      have hsplit : ((List.range (t + 1)).map (fun k =>
          (((if (x.t == k) = true then x :: xs.filter (fun y => y.t == k) else xs.filter (fun y => y.t == k)).map
            (·.seg.data.length)).sum))).sum =
          ((List.range (t + 1)).map (fun k => if x.t = k then x.seg.data.length else 0)).sum +
          ((List.range (t + 1)).map (fun k => ((xs.filter (fun y => y.t == k)).map (·.seg.data.length)).sum)).sum := by
        have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
            (l.map (fun k => f k + g k)).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with
          | nil => simp
          | cons y ys ihl => simp [ihl]; omega
        rw [← hsum_add]
        congr 1; apply List.map_congr_left; intro k _; exact hmap k
      rw [hsplit, ← ih]
      have hkronecker : ∀ (n a v : Nat),
          ((List.range n).map (fun k => if a = k then v else 0)).sum =
            if a < n then v else 0 := by
        intro n a v; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihn]
          by_cases hlt : a < n
          · have hne : a ≠ n := by omega
            have hlt' : a < n + 1 := by omega
            simp [hlt, hne, hlt']
          · by_cases heq : a = n
            · subst heq; simp [hlt]
            · have hlt' : ¬ (a < n + 1) := by omega
              simp [hlt, heq, hlt']
      rw [hkronecker]
      by_cases hle : x.t ≤ t
      · have hlt : x.t < t + 1 := by omega
        simp [hle, hlt]
      · have hlt : ¬ (x.t < t + 1) := by omega
        simp [hle, hlt]
  exact hgen (txs p)

private theorem bytesSent_sub_le (p : List Event) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hbound : ∀ t, bytesAt p t < 2 ^ 31) :
    bytesSent p t₂ - bytesSent p t₁ < (t₂ - t₁ + 1) * 2 ^ 31 := by
  rw [bytesSent_eq_sum_range, bytesSent_eq_sum_range]
  have hsplit : List.range (t₂ + 1) = List.range (t₁ + 1) ++ (List.range (t₂ - t₁)).map (· + (t₁ + 1)) := by
    have haux : ∀ (a d : Nat), List.range (a + d) = List.range a ++ (List.range d).map (· + a) := by
      intro a d; induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
          List.map_singleton, List.append_assoc]
        congr 1; simp [Nat.add_comm]
    have heq : t₂ + 1 = (t₁ + 1) + (t₂ - t₁) := by omega
    rw [heq]; exact haux (t₁ + 1) (t₂ - t₁)
  rw [hsplit, List.map_append, List.sum_append, Nat.add_sub_cancel_left]
  have hsum_lt : ∀ (l : List Nat) (f : Nat → Nat), (∀ k, f k < 2 ^ 31) →
      (l.map f).sum ≤ l.length * (2 ^ 31 - 1) := by
    intro l f hf; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hf x
      have h2 := Nat.succ_mul xs.length (2 ^ 31 - 1)
      omega
  have h1 := hsum_lt ((List.range (t₂ - t₁)).map (· + (t₁ + 1))) (bytesAt p) hbound
  simp only [List.length_map, List.length_range] at h1
  have hmul : (t₂ - t₁) * (2 ^ 31 - 1) ≤ (t₂ - t₁) * 2 ^ 31 :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul2 : (t₂ - t₁) * 2 ^ 31 + 2 ^ 31 = (t₂ - t₁ + 1) * 2 ^ 31 := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- If at most `2^31 - 1` payload octets are sent in any single millisecond `t`, then
the 1 ms identity clock `{ ticks := id, offset := 0 }` satisfies `TsClockOk` with `tolPpm = 0`. -/
theorem tsClockOk_of_bytesAt_lt (p : List Event) (hbound : ∀ t, bytesAt p t < 2 ^ 31) :
    TsClockOk { ticks := id, offset := 0 } 0 (bytesSent p) mslMs := by
  refine ⟨?_, fun _ _ h => h, fun t₁ t₂ h => ⟨by dsimp only [id]; omega, by dsimp only [id]; omega⟩, ?_,
    fun t₁ t₂ h => bytesSent_sub_le p h hbound,
    fun t₁ t₂ h1 h2 => by unfold mslMs at h2; dsimp only [id]; omega⟩
  · refine ⟨by omega, 1, 1, by omega, by omega, by omega, by omega, fun t₁ t₂ _ => ?_⟩
    dsimp only [id]
    omega
  · rw [bytesSent_eq_sum_range]
    simp only [Nat.zero_add, List.range_one, List.map_singleton, List.sum_singleton]
    exact hbound 0

/-- The same clock criterion from the per-millisecond byte rise saved by a row. -/
theorem tsClockOk_of_bytesSent_step (p : List Event)
    (step : ∀ t, bytesSent p t - (if t = 0 then 0 else bytesSent p (t - 1)) < 2 ^ 31) :
    TsClockOk { ticks := id, offset := 0 } 0 (bytesSent p) mslMs := by
  apply tsClockOk_of_bytesAt_lt p
  intro t
  have bound := step t
  cases t with
  | zero =>
    simpa only [↓reduceIte, Nat.sub_zero, bytesSent_eq_sum_range, Nat.zero_add,
      List.range_one, List.map_singleton, List.sum_singleton] using bound
  | succ t =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel] at bound
    rw [bytesSent_eq_sum_range p (t + 1), bytesSent_eq_sum_range p t, List.range_succ,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.add_sub_cancel_left] at bound
    exact bound

/-! ## 4. `ValidTraceUntimed` preservation for `p ++ [.sent x]` -/

/-- General `ValidTraceUntimed` snoc theorem for `p ++ [.sent x]`. -/
theorem validTraceUntimed_snoc_sent {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (x : Tx)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hports : ∀ y ∈ p.filterMap (fun e => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none),
      y = (x.seg.header.srcPort, x.seg.header.dstPort))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap →
      (sndState a (p ++ [.sent x])).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift)
    (ht : ∀ ev ∈ p, ev.time ≤ x.t)
    (hts : a.tsOk = true → (txs (p ++ [.sent x])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent (p ++ [.sent x])) mslMs)
    (hisn : !(ourSyns (p ++ [.sent x])).isEmpty = true →
      IsnClockOk (cfgOf secret).isnClock tolPpm ∧ IsnKeyedOk cfgOf)
    (hack_allow : bareAck a p x.seg = true → windowUpdate a p x.seg = false →
      0 < (ackAllowance a p).1)
    (hag' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [.sent x]) a)
    (hne : ended p = false)
    (hnpa : pendingAbort a p = false)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ x.t))
    (hsend : SendOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.sent x]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, _, hPl1, hPl2, hTimes, _, _, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, hcap, hPl1, hPl2,
    timesOk_snoc p (.sent x) hTimes ht, hts, hisn, ?_, ?_⟩
  -- ConnectionPortsOk
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    have hsingle : ∀ (f : Event → Option (UInt16 × UInt16)),
        f (.sent x) = some (x.seg.header.srcPort, x.seg.header.dstPort) →
        [Event.sent x].filterMap f = [(x.seg.header.srcPort, x.seg.header.dstPort)] :=
      fun f hf => by simp [hf]
    rw [hsingle _ rfl]
    intro u hu v hv
    rw [List.mem_append, List.mem_singleton] at hu hv
    rcases hu with hu | rfl <;> rcases hv with hv | rfl
    · exact hPorts u hu v hv
    · exact hports u hu
    · exact (hports v hv).symm
    · rfl
  -- AckCountOk
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [List.take_append_of_le_length hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.sent x]).take n = p ++ [Event.sent x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_sent, rxs_snoc_sent]
        by_cases hspend : (bareAck a p x.seg && !windowUpdate a p x.seg) = true
        · rw [hspend]; simp only [↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hspend
          have hpos := hack_allow hspend.1 hspend.2
          have hinv := acksSpent_add_ackAllowance_le_rxs a p hAckCnt
          omega
        · have hf : (bareAck a p x.seg && !windowUpdate a p x.seg) = false :=
            Bool.eq_false_iff.mpr hspend
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have := hAckCnt.1 p.length
          rwa [List.take_length] at this
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · exact hack_allow
  -- EventOk
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · exact ⟨hag', hne, fun _ => ⟨x, rfl⟩,
        fun h => absurd h (by simp [hnpa]),
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        hsend⟩

#print axioms receiveState_snoc_sent_eq
#print axioms acksSpent_add_ackAllowance_le_rxs
#print axioms tsClockOk_of_bytesAt_lt
#print axioms validTraceUntimed_snoc_sent

end TcpLayerTopTimersSendRfc
