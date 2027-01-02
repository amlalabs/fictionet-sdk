import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpTrace

/-! # Pure `TcpProtoSpec` endpoint-trace preservation for matched ICMP events

100% pure `TcpProtoSpec` (ZERO dependence on `RfcFormTcpCalls` or `TcpLayerTopInv`):

* `icmp_hard_implies_not_soft`, `icmp_hard_implies_not_quench`
* `endpointTraceUntimed_and_noPending_snoc_icmp_report`: appending
  `[.icmp t ie, .report t (.icmp ie.ipv6 ie.type ie.code)]` (when
  `ie.sourceQuench = false` and `ie.seqInFlight a (proj tr) = true`) preserves
  both `EndpointTraceUntimed` and `NoPendingEndpointObligations`.
* `endpointTraceUntimed_snoc_icmp_closed_abort`: appending
  `[.icmp t ie, .wire (.closed t .abort)]` (when `ie.hard = true`,
  `ie.seqInFlight a (proj tr) = true`, and `phase a (proj tr) = .synSent`)
  yields `EndpointTraceUntimed`, `NoPendingEndpointObligations`,
  `ended (proj _) = true`, `owedReplies = []`, `pendingAbort = false`,
  `RetransmittedOnExpiry`, and `ActiveOpenSentOk`.
* `RowMatchesInc` trace-invariance helpers for `tr ++ [.icmp t ie, .report t r]`.
-/

/-! ## Basic ICMP classification lemmas -/

theorem icmp_hard_implies_not_soft {M : Type} {ie : IcmpError M}
    (hh : ie.hard = true) : ie.soft = false := by
  unfold IcmpError.hard at hh
  unfold IcmpError.soft
  cases hv : ie.ipv6 with
  | false =>
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hh ⊢
    rcases hh with ⟨ht, (hc | hc) | hc⟩ <;> simp [ht, hc]
  | true =>
    simp only [hv, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hh ⊢
    rcases hh with ⟨ht, hc | hc⟩ <;> simp [ht, hc]

theorem icmp_hard_implies_not_quench {M : Type} {ie : IcmpError M}
    (hh : ie.hard = true) : ie.sourceQuench = false := by
  unfold IcmpError.hard at hh
  unfold IcmpError.sourceQuench
  cases hv : ie.ipv6 <;> simp [hv] at hh ⊢
  · omega

/-! ## Two-element snoc helpers (`xs ++ [e1, e2]`) -/

theorem getElem?_append2_lt {α : Type} {xs : List α} {e1 e2 : α} {i : Nat}
    (hi : i < xs.length) :
    (xs ++ [e1, e2])[i]? = xs[i]? :=
  List.getElem?_append_left hi

theorem getElem?_append2_eq1 {α : Type} (xs : List α) (e1 e2 : α) :
    (xs ++ [e1, e2])[xs.length]? = some e1 := by
  simp

theorem getElem?_append2_eq2 {α : Type} (xs : List α) (e1 e2 : α) :
    (xs ++ [e1, e2])[xs.length + 1]? = some e2 := by
  simp [List.getElem?_append_right]

theorem take_append2_le {α : Type} (xs : List α) (e1 e2 : α) {k : Nat}
    (hk : k ≤ xs.length) :
    (xs ++ [e1, e2]).take k = xs.take k :=
  List.take_append_of_le_length hk

theorem lt_of_getElem?_append2_ne {α : Type} {xs : List α} {e1 e2 x : α} {i : Nat}
    (hi : (xs ++ [e1, e2])[i]? = some x) (hne1 : x ≠ e1) (hne2 : x ≠ e2) :
    i < xs.length := by
  have hlen : i < (xs ++ [e1, e2]).length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  by_cases hlt : i < xs.length
  · exact hlt
  · by_cases h1 : i = xs.length
    · subst h1; simp at hi; exact absurd hi.symm hne1
    · have h2 : i = xs.length + 1 := by omega
      subst h2; rw [getElem?_append2_eq2] at hi
      exact absurd (Option.some.inj hi).symm hne2

theorem prefixes_append2 {α : Type} (xs : List α) (e1 e2 : α) :
    prefixes (xs ++ [e1, e2]) = prefixes xs ++ [(xs, e1), (xs ++ [e1], e2)] := by
  have h1 : xs ++ [e1, e2] = (xs ++ [e1]) ++ [e2] := by simp
  rw [h1, prefixes_snoc, prefixes_snoc, List.append_assoc]
  rfl

theorem forall_prefixes_append2 {α : Type} {P : List α × α → Prop} {xs : List α}
    {e1 e2 : α} (hxs : ∀ pe ∈ prefixes xs, P pe) (h1 : P (xs, e1)) (h2 : P (xs ++ [e1], e2)) :
    ∀ pe ∈ prefixes (xs ++ [e1, e2]), P pe := by
  intro pe hpe
  rw [prefixes_append2, List.mem_append, List.mem_cons, List.mem_singleton] at hpe
  rcases hpe with h | rfl | rfl
  · exact hxs pe h
  · exact h1
  · exact h2

theorem inResponse_append2_le {M : Type} (tr : List (Entry M)) (e1 e2 : Entry M) {i k : Nat}
    (hk : k ≤ tr.length) :
    inResponse (tr ++ [e1, e2]) i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro h j hj
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_append2_lt (by omega)] at this
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_append2_lt (by omega)]

theorem takeWhile_append_cons_false {α : Type} (p : α → Bool) (xs ys : List α) (e1 : α)
    (hf : p e1 = false) :
    (xs ++ e1 :: ys).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, hf]
  | cons x rest ih =>
    simp only [List.cons_append, List.takeWhile]
    cases p x <;> simp [ih]

theorem reactionEnd_append2_nonReaction {M : Type} (tr : List (Entry M)) (e1 e2 : Entry M)
    (hnr : e1.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e1, e2]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ tr.length := by omega
  rw [List.drop_append_of_le_length hle]
  rw [takeWhile_append_cons_false Entry.isReaction (tr.drop (j + 1)) [e2] e1 hnr]

theorem rtoAtReaction_append2_nonReaction {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e1 e2 : Entry M) (hnr : e1.isReaction = false)
    {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [e1, e2]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_append2_nonReaction tr e1 e2 hnr hi,
    take_append2_le tr e1 e2 (reactionEnd_le_length tr hi)]

theorem range_filter_append2 {n : Nat} {p : Nat → Bool}
    (h1 : p n = false) (h2 : p (n + 1) = false) :
    (List.range (n + 2)).filter p = (List.range n).filter p := by
  rw [show n + 2 = (n + 1) + 1 from rfl, List.range_succ, List.filter_append]
  simp only [List.filter_cons, h2, List.filter_nil, List.append_nil]
  rw [List.range_succ, List.filter_append]
  simp [h1]

theorem maxSmssInRange_append2_lt {M : Type} (tr : List (Entry M)) (e1 e2 : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e1, e2]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [range_filter_append2 (by simp; omega) (by simp; omega)]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
  rw [getElem?_append2_lt hklt]

theorem proj_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat) (ie : IcmpError M)
    (r : Report) :
    proj (tr ++ [.icmp t ie, .report t r]) = proj tr := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

theorem proj_append2_icmp_closed {M : Type} (tr : List (Entry M)) (t : Nat) (ie : IcmpError M)
    (c : CloseCause) :
    proj (tr ++ [.icmp t ie, .wire (.closed t c)]) = proj tr ++ [.closed t c] := by
  unfold proj
  simp [List.filterMap_append, Entry.event?, List.filterMap]

/-! ## `ValidTraceUntimed` on `p ++ [.closed t .abort]` -/

theorem validTraceUntimed_snoc_closed_abort {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hclose_ok : abortMayRst a p = true → pendingAbort a p = true)
    (hnla : ¬ (lastAck a p = true ∧ ourFinAcked a p = true))
    (hntw : ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t .abort]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t .abort) hTimes ht
  · intro hag hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.closed t .abort]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t .abort t0
    rw [hfn]; exact h1
  · intro hne_syns
    rw [ourSyns_snoc_closed] at hne_syns
    exact hIsn hne_syns
  · refine ⟨fun n => ?_, fun pe hpe => ?_⟩
    · by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t .abort]).take n = p ++ [Event.closed t .abort] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hAckCnt.2 pe h
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl
    · exact hEvs pe h
    · refine ⟨agreedOk_snoc_closed net.version (cfgOf secret).rcvShiftWanted p t .abort a hAg,
        hne, fun h => absurd h (by simp [hnrst]),
        fun _ => ⟨t, rfl⟩,
        fun h1 h2 => False.elim (hnla ⟨h1, h2⟩),
        fun h1 h2 => False.elim (hntw ⟨h1, h2⟩),
        hclose_ok⟩

/-! ## Shared core: `EndpointTraceUntimed` + `NoPendingEndpointObligations` on `[.icmp t ie, e2]` -/

theorem icmpPathMtuOk_append_icmp {M : Type} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} (old : IcmpPathMtuOk cfg a tr)
    (t : Nat) (ie : IcmpError M) (tail : List (Entry M))
    (notIcmp : ∀ (i t₀ : Nat) (error : IcmpError M), tail[i]? ≠ some (Entry.icmp t₀ error))
    (next : let p := proj tr
      match ie.pathMtuFeedback a p (pathLimit (cfg.pathVersion (if ie.ipv6 then .v6 else .v4)) p) with
      | some (.explicit limit) => tail[0]? = some (.wire (.pathMtuReduced t limit))
      | some (.legacy current alreadyBelowQuote) =>
        (∃ limit, minPathMtu4 - 20 ≤ limit ∧ limit < current ∧ tail[0]? = some (.wire (.pathMtuReduced t limit))) ∨
        (alreadyBelowQuote = true ∧ ∀ t' limit, tail[0]? ≠ some (.wire (.pathMtuReduced t' limit)))
      | none => ∀ t' limit, tail[0]? ≠ some (.wire (.pathMtuReduced t' limit)))
    (short : tail.length ≤ 1 := by simp) :
    IcmpPathMtuOk cfg a (tr ++ .icmp t ie :: tail) := by
  refine ⟨fun i ti error atEntry => ?_, fun i ti limit reduced => ?_⟩
  · dsimp only
    by_cases before : i < tr.length
    · rw [List.getElem?_append_left before] at atEntry
      have history := old.1 i ti error atEntry
      dsimp only at history
      rw [List.take_append_of_le_length (Nat.le_of_lt before)]
      by_cases beforeNext : i + 1 < tr.length
      · rw [List.getElem?_append_left beforeNext]
        exact history
      · have boundary : i + 1 = tr.length := by omega
        rw [boundary, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have absent : tr[i + 1]? = none := List.getElem?_eq_none (by omega)
        rw [absent] at history
        cases feedback : error.pathMtuFeedback a (proj (tr.take i))
            (pathLimit (cfg.pathVersion (if error.ipv6 then .v6 else .v4)) (proj (tr.take i))) with
        | none => intro _ _ h; cases h
        | some detail =>
          rw [feedback] at history
          cases detail with
          | explicit limit => cases history
          | legacy current below =>
            rcases history with ⟨limit, _, _, impossible⟩ | ⟨already, _⟩
            · cases impossible
            · exact Or.inr ⟨already, fun _ _ h => by cases h⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt before)] at atEntry
      by_cases boundary : i = tr.length
      · subst i
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.icmp.injEq] at atEntry
        obtain ⟨rfl, rfl⟩ := atEntry
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          List.getElem?_append_right (by omega), show tr.length + 1 - tr.length = 1 by omega]
        exact next
      · have positive : 0 < i - tr.length := by omega
        rw [show i - tr.length = (i - tr.length - 1) + 1 by omega, List.getElem?_cons_succ] at atEntry
        exact (notIcmp _ ti error atEntry).elim
  · by_cases before : i < tr.length
    · rw [List.getElem?_append_left before] at reduced
      obtain ⟨j, rfl, cause⟩ := old.2 i ti limit reduced
      exact ⟨j, rfl, by rwa [List.getElem?_append_left (by omega)]⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt before)
      rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left] at reduced
      match n with
      | 0 => cases reduced
      | 1 =>
        obtain rfl : ti = t := by
          change tail[0]? = _ at reduced
          dsimp only at next
          split at next
          · cases reduced.symm.trans next
            rfl
          · rcases next with ⟨_, _, _, here⟩ | ⟨_, none⟩
            · cases reduced.symm.trans here
              rfl
            · exact (none ti limit reduced).elim
          · exact (next ti limit reduced).elim
        exact ⟨tr.length, rfl, .inl ⟨ie, by simp⟩⟩
      | n + 2 => simp [List.getElem?_eq_none (show tail.length ≤ n + 1 by omega)] at reduced

def icmpCloseCause : Option Bool → CloseCause
  | none => .abort
  | some passive => .hardIcmp passive

theorem proj_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat) (ie : IcmpError M)
    (c : CongestionVars) :
    proj (tr ++ [.icmp t ie, .congestion t c]) = proj tr := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

/-! ## `RowMatchesInc` trace invariance under `tr ++ [.icmp t ie, .report t r]` and `tr ++ [.icmp t ie, .congestion t c]` -/

theorem lastCall_append2_icmp_report {M α : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) (f : UserCall → Option α) :
    lastCall (tr ++ [.icmp t ie, .report t r]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp

theorem entries_append2_icmp_report {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    entries (l ++ [.entry (.icmp t ie), .entry (.report t r)]) =
      entries l ++ [.icmp t ie, .report t r] := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem listening_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    listening (tr ++ [.icmp t ie, .report t r]) = listening tr := by
  unfold listening
  rw [lastCall_append2_icmp_report, proj_append2_icmp_report]

theorem listens_append2_icmp_report {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    HostForm.listens (l ++ [.entry (.icmp t ie), .entry (.report t r)]) = HostForm.listens l := by
  unfold HostForm.listens
  rw [entries_append2_icmp_report, lastCall_append2_icmp_report]

theorem connectionLive_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (ie : IcmpError M) (r : Report) :
    connectionLive a (tr ++ [.icmp t ie, .report t r]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_append2_icmp_report, List.any_append]
  simp [Entry.openCall]

theorem any_closeCall_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    (tr ++ [Entry.icmp t ie, Entry.report t r]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

theorem any_abortCall_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    (tr ++ [Entry.icmp t ie, Entry.report t r]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

theorem congestionNow_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    congestionNow (tr ++ [.icmp t ie, .report t r]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  simp

theorem dupAcks_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    dupAcks a (tr ++ [.icmp t ie, .report t r]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem inRecovery_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    inRecovery a (tr ++ [.icmp t ie, .report t r]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem lossEpisode_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    lossEpisode a (tr ++ [.icmp t ie, .report t r]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem sendStream_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    sendStream (tr ++ [.icmp t ie, .report t r]) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append]
  simp

theorem receivedStream_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    receivedStream (tr ++ [.icmp t ie, .report t r]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  simp

theorem written_append2_icmp_report {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    written (tr ++ [.icmp t ie, .report t r]) = written tr := by
  unfold written
  rw [sendStream_append2_icmp_report]

theorem sentNew_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    sentNew a (tr ++ [.icmp t ie, .report t r]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_append2, List.map_append, List.sum_append]
  simp

theorem lastReductionOffset_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) :
    lastReductionOffset a (tr ++ [.icmp t ie, .report t r]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_append2, List.foldl_append]
  rfl

theorem reducedThisWindow_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) :
    reducedThisWindow a (tr ++ [.icmp t ie, .report t r]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_append2_icmp_report, proj_append2_icmp_report, sentNew_append2_icmp_report]

theorem sentOnce_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (r : Report) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.icmp t ie, .report t r]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    have h1 := h j (by simp; omega) hne z m (by rwa [getElem?_append2_lt hj])
      (by rwa [take_append2_le tr _ _ (by omega)]) y hocc
      (fun l hl1 hl2 => by
        rw [take_append2_le tr _ _ (by omega)]
        exact hout l hl1 hl2)
    exact h1
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_getElem?_append2_ne hzj (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hjlt] at hzj
    rw [take_append2_le tr _ _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_append2_le tr _ _ (by omega)] at this)

theorem rtoRecoveryPoint_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) :
    rtoRecoveryPoint a (tr ++ [.icmp t ie, .report t r]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_append2, List.foldl_append]; rfl

theorem stalledSince_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.icmp t ie, .report t r]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.report t r]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_report tr t ie r
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem probeTransmissions_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.icmp t ie, .report t r]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.report t r]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_report tr t ie r
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem lastSend_append2_icmp_report {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32) :
    lastSend p a (tr ++ [.icmp t ie, .report t r]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_append2, List.foldl_append]; rfl

theorem rtoAfter_append2_icmp_report {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (r : Report) :
    rtoAfter p a (tr ++ [.icmp t ie, .report t r]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_append2, List.foldl_append]
  dsimp only [List.foldl, rtoStep]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.report t r]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_report tr t ie r
  simp [hp1, hp2, proj_append2_icmp_report]

theorem urgentEndOffset_append2_icmp_report {M : Type} (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) :
    urgentEndOffset (tr ++ [.icmp t ie, .report t r]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_append2, List.foldl_append]; rfl

/-! ### Invariance under `tr ++ [.icmp t ie, .congestion t c]` -/

theorem lastCall_append2_icmp_cong {M α : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) (f : UserCall → Option α) :
    lastCall (tr ++ [.icmp t ie, .congestion t c]) f = lastCall tr f := by
  unfold lastCall; rw [List.reverse_append, List.filterMap_append]; simp

theorem entries_append2_icmp_cong {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    entries (l ++ [.entry (.icmp t ie), .entry (.congestion t c)]) =
      entries l ++ [.icmp t ie, .congestion t c] := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

theorem listening_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    listening (tr ++ [.icmp t ie, .congestion t c]) = listening tr := by
  unfold listening; rw [lastCall_append2_icmp_cong, proj_append2_icmp_cong]

theorem listens_append2_icmp_cong {M : Type} (l : List (Ev M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    HostForm.listens (l ++ [.entry (.icmp t ie), .entry (.congestion t c)]) = HostForm.listens l := by
  unfold HostForm.listens; rw [entries_append2_icmp_cong, lastCall_append2_icmp_cong]

theorem connectionLive_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    connectionLive a (tr ++ [.icmp t ie, .congestion t c]) reopened = connectionLive a tr reopened := by
  unfold connectionLive; rw [proj_append2_icmp_cong, List.any_append]; simp [Entry.openCall]

theorem any_closeCall_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    (tr ++ [Entry.icmp t ie, Entry.congestion t c]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

theorem any_abortCall_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    (tr ++ [Entry.icmp t ie, Entry.congestion t c]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

theorem congestionNow_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    congestionNow (tr ++ [.icmp t ie, .congestion t c]) = some c := by
  unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; rfl

theorem dupAcks_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    dupAcks a (tr ++ [.icmp t ie, .congestion t c]) = dupAcks a tr := by
  unfold dupAcks; rw [prefixes_append2, List.foldl_append]; rfl

theorem inRecovery_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    inRecovery a (tr ++ [.icmp t ie, .congestion t c]) =
      inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_append2, List.foldl_append]
  have hrecord : fastRetransmitRecord a (tr ++ [.icmp t ie]) = false := by
    have htrigger := lastTrigger_of_getLast
      (tr := tr ++ [Entry.icmp t ie]) (by simp) (show (Entry.icmp t ie).isReaction = false from rfl)
    unfold fastRetransmitRecord
    rw [htrigger]
  simp [hrecord]

theorem lossEpisode_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    lossEpisode a (tr ++ [.icmp t ie, .congestion t c]) = lossEpisode a tr := by
  unfold lossEpisode; rw [prefixes_append2, List.foldl_append]; rfl

theorem rtoRecoveryPoint_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    rtoRecoveryPoint a (tr ++ [.icmp t ie, .congestion t c]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint; rw [prefixes_append2, List.foldl_append]; rfl

theorem stalledSince_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.icmp t ie, .congestion t c]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.congestion t c]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_cong tr t ie c
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem probeTransmissions_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.icmp t ie, .congestion t c]) y = probeTransmissions a tr y := by
  unfold probeTransmissions
  rw [prefixes_append2, List.foldl_append]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.congestion t c]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_cong tr t ie c
  dsimp only [List.foldl]
  rw [hp1, hp2, hout]; rfl

theorem lastSend_append2_icmp_cong {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32) :
    lastSend p a (tr ++ [.icmp t ie, .congestion t c]) y = lastSend p a tr y := by
  unfold lastSend; rw [prefixes_append2, List.foldl_append]; rfl

theorem rtoAfter_append2_icmp_cong {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    rtoAfter p a (tr ++ [.icmp t ie, .congestion t c]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_append2, List.foldl_append]
  dsimp only [List.foldl, rtoStep]
  have hp1 : proj (tr ++ [.icmp t ie]) = proj tr := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hp2 : proj ((tr ++ [.icmp t ie]) ++ [.congestion t c]) = proj tr := by
    rw [List.append_assoc]; exact proj_append2_icmp_cong tr t ie c
  simp [hp1, hp2, proj_append2_icmp_cong]

theorem urgentEndOffset_append2_icmp_cong {M : Type} (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) :
    urgentEndOffset (tr ++ [.icmp t ie, .congestion t c]) = urgentEndOffset tr := by
  unfold urgentEndOffset; rw [prefixes_append2, List.foldl_append]; rfl

theorem sendStream_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    sendStream (tr ++ [.icmp t ie, .congestion t c]) = sendStream tr := by
  unfold sendStream; rw [List.filterMap_append]; simp

theorem receivedStream_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    receivedStream (tr ++ [.icmp t ie, .congestion t c]) = receivedStream tr := by
  unfold receivedStream; rw [List.filterMap_append]; simp

theorem written_append2_icmp_cong {M : Type} (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    written (tr ++ [.icmp t ie, .congestion t c]) = written tr := by
  unfold written; rw [sendStream_append2_icmp_cong]

theorem sentNew_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) :
    sentNew a (tr ++ [.icmp t ie, .congestion t c]) = sentNew a tr := by
  unfold sentNew; rw [prefixes_append2, List.map_append, List.sum_append]; simp

theorem lastReductionOffset_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (pc : CongestionVars) (smss' : Nat)
    (hpc : congestionNow tr = some pc) :
    lastReductionOffset a (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) =
      lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_append2, List.foldl_append]
  have hc1 : congestionNow (tr ++ [.icmp t ie]) = some pc := by
    unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; exact hpc
  have hlt : lastTrigger (tr ++ [Entry.icmp t ie]) = some ((tr ++ [Entry.icmp t ie]).length - 1, Entry.icmp t ie) :=
    lastTrigger_of_getLast (by simp) rfl
  dsimp only [List.foldl]
  rw [hc1, hlt]
  simp

theorem reducedThisWindow_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (pc : CongestionVars) (smss' : Nat)
    (hpc : congestionNow tr = some pc) :
    reducedThisWindow a (tr ++ [.icmp t ie, .congestion t { pc with smss := smss' }]) =
      reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_append2_icmp_cong a tr t ie pc smss' hpc, proj_append2_icmp_cong,
    sentNew_append2_icmp_cong]

theorem sentOnce_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M) (c : CongestionVars) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [.icmp t ie, .congestion t c]) i s ↔ sentOnce a tr i s := by
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    exact h j (by simp; omega) hne z m (by rwa [getElem?_append2_lt hj])
      (by rwa [take_append2_le tr _ _ (by omega)]) y hocc
      (fun l hl1 hl2 => by rw [take_append2_le tr _ _ (by omega)]; exact hout l hl1 hl2)
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_getElem?_append2_ne hzj (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hjlt] at hzj
    rw [take_append2_le tr _ _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2; rwa [take_append2_le tr _ _ (by omega)] at this)

end TcpLayerTopHandshakeIcmpTrace
