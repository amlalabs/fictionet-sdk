import TcpLayer.Lemmas.Row.Recovery
import TcpLayer.Lemmas.Data.General.Go.React.Inputs
/-! # The ACK-stage arms of `RowRecovery` (`TcpLayerTopRowRecoveryAck`)

The recovery facts of a processed open row (ESTABLISHED, FIN-WAIT-1/2,
CLOSE-WAIT, CLOSING, LAST-ACK) after its ACK stage, one arm per native ACK
case, against the log `entries inc.log ++ .received x m :: es` with reaction
entries `es` (`ProcOut.burst` with `reaction_of_react`).

* `adv_syncs`: an ACK of new data outside a recovery entry (RFC 5681 section
  3.1, RFC 6298 section 5.3, RFC 6582 section 3.2 partial and full ACKs).
  NewReno's recovery end, the Limited Transmit count, the RTO origin and the
  post-RTO RecoveryPoint of the row after the ACK, from the old row's and the
  native facts of the arm: SND.UNA moves forward within SND.MAX, ISS, SND.MAX
  and `recover` are kept, the stall restarts at the arrival with no expiries
  counted, and a loss detection among the reactions that puts NewReno's end at
  SND.MAX came with `recover` at SND.MAX - 1 (`loss`). `loss_of_noEp` (no
  episode open after the step) and `loss_of_open` (an episode already open after
  the arrival) discharge `loss`.
* `dup_syncs`: an arrival that acknowledges nothing new and does not start fast
  retransmit (a first or second duplicate, `noEnter_of_lt`; a window update).
* `enter_syncs`: the third duplicate ACK (RFC 5681 section 3.2, RFC 6582
  section 3.2 step 1) or a SACK loss entry (RFC 6675 section 5) on an arrival
  that acknowledges nothing new: native `recover` is set to SND.MAX - 1.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecoveryAck

open TcpLayerTopRowRecovery

/-- Two positions less than 2^32 apart, the lower strictly below, have different
32-bit sequence numbers. -/
theorem ofNat_ne_of_lt {a b : Nat} (h : a < b) (hb : b - a < 4294967296) :
    UInt32.ofNat a ≠ UInt32.ofNat b := by
  intro e
  have h2 := congrArg UInt32.toNat e
  have h3 : a % 4294967296 = b % 4294967296 := by simpa [UInt32.toNat_ofNat] using h2
  omega

/-- A loss detection among reaction entries leaves a loss episode open: it opens
one or keeps the open one, and no reaction entry ends it. -/
theorem lossEpisode_isSome_of_lossDetected (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) (hmem : ∃ t y, Entry.lossDetected t y ∈ es) :
    (lossEpisode a (tr ++ es)).1.isSome = true := by
  obtain ⟨t, y, hm⟩ := hmem
  obtain ⟨es1, es2, rfl⟩ := List.append_of_mem hm
  have q2 : ∀ e ∈ es2, Reaction e := fun e he => q e (by simp [he])
  rw [show tr ++ (es1 ++ Entry.lossDetected t y :: es2) =
    (tr ++ es1 ++ [Entry.lossDetected t y]) ++ es2 by simp]
  cases hnone : (lossEpisode a ((tr ++ es1 ++ [Entry.lossDetected t y]) ++ es2)).1 with
  | some _ => rfl
  | none =>
    have h := lossEpisode_none_of_append_reaction a _ es2 q2 hnone
    unfold lossEpisode at h
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    dsimp only at h
    split at h
    · rename_i ep hep
      rw [hep] at h
      cases h
    · cases h

/-- A processed row in fast recovery needs a loss detection in its receive
reactions when the log had no episode immediately after the receive. -/
theorem lossDetected_of_fast_after_receive {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (matched : RowMatchesInc lwB lwE l nm row inc') (four : HasFourTuple row.state)
    (establishedRow : established inc'.agreed inc'.proto = true)
    (fast : row.congestion.recovery = .Fast)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (noEpisode : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none) :
    ∃ t y, Entry.lossDetected t y ∈ es := by
  obtain ⟨_, _, _, _, _, fastSync, inRecoveryEpisode, _⟩ := matched.cong_sync four establishedRow
  have finalOpen := (fastSync.mp fast).elim inRecoveryEpisode id
  by_contra missing
  have kept := lossEpisode_none_append inc.agreed (entries inc.log ++ [.received x m]) es
    noEpisode (fun e member t y equal => missing ⟨t, y, equal ▸ member⟩)
  have finalLog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  rw [agreed, finalLog, kept] at finalOpen
  cases finalOpen

/-- NewReno's recovery end over reaction entries while a loss episode is open:
a loss detection inside an episode does not move it. -/
theorem newRenoRecoveryEnd_append_reaction_open (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) (hopen : (lossEpisode a tr).1.isSome = true) :
    newRenoRecoveryEnd a (tr ++ es) = newRenoRecoveryEnd a tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    have hopen' : (lossEpisode a (tr ++ [e])).1.isSome = true := by
      cases hn : (lossEpisode a (tr ++ [e])).1 with
      | some _ => rfl
      | none =>
        rw [lossEpisode_none_of_snoc_reaction a tr e qe hn] at hopen
        cases hopen
    have hstep : newRenoRecoveryEnd a (tr ++ [e]) = newRenoRecoveryEnd a tr := by
      rcases qe with qq | ⟨t, y, rfl⟩
      · exact newRenoRecoveryEnd_snoc_quiet a tr e qq
      · have hv : newRenoRecoveryEnd a (tr ++ [.lossDetected t y]) =
            if (lossEpisode a tr).1.isNone then some (sndState a (proj tr)).nxt
            else newRenoRecoveryEnd a tr := by
          unfold newRenoRecoveryEnd
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hn : (lossEpisode a tr).1.isNone = false := by
          cases h1 : (lossEpisode a tr).1 with
          | none => rw [h1] at hopen; cases hopen
          | some _ => rfl
        rw [hv, hn, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) hopen', hstep]

/-- NewReno's recovery end over reaction entries with no episode open before
them and a loss detection among them: the first one opens an episode and puts
the end at SND.NXT, which the reactions keep. -/
theorem newRenoRecoveryEnd_append_reaction_loss (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) (hnone : (lossEpisode a tr).1 = none)
    (hl : ∃ t y, Entry.lossDetected t y ∈ es) :
    newRenoRecoveryEnd a (tr ++ es) = some (sndState a (proj tr)).nxt := by
  induction es generalizing tr with
  | nil =>
    obtain ⟨_, _, h⟩ := hl
    cases h
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    have q' : ∀ x ∈ es, Reaction x := fun x hx => q x (List.mem_cons_of_mem e hx)
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    by_cases he : ∃ t y, e = Entry.lossDetected t y
    · obtain ⟨t, y, rfl⟩ := he
      have hopen := lossEpisode_isSome_of_lossDetected a tr [.lossDetected t y]
        (fun e he => by
          rw [List.mem_singleton] at he
          rw [he]
          exact Or.inr ⟨t, y, rfl⟩)
        ⟨t, y, List.mem_singleton_self _⟩
      rw [newRenoRecoveryEnd_append_reaction_open a _ es q' hopen]
      unfold newRenoRecoveryEnd
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      simp [hnone]
    · have qq : Quiet e := by
        rcases qe with qq | hld
        · exact qq
        · exact absurd hld he
      have hl' : ∃ t y, Entry.lossDetected t y ∈ es := by
        obtain ⟨t, y, hm⟩ := hl
        rcases List.mem_cons.mp hm with h1 | h1
        · exact absurd ⟨t, y, h1.symm⟩ he
        · exact ⟨t, y, h1⟩
      rw [ih (tr ++ [e]) q' (by rw [lossEpisode_snoc_quiet a tr e qq]; exact hnone) hl',
        sndState_snoc_reaction a tr e qe]

/-- NewReno's recovery end at SND.NXT stays there over reaction entries. -/
theorem newRenoRecoveryEnd_append_reaction_atNxt (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) (h : newRenoRecoveryEnd a tr = some (sndState a (proj tr)).nxt) :
    newRenoRecoveryEnd a (tr ++ es) = some (sndState a (proj tr)).nxt := by
  rcases newRenoRecoveryEnd_append_reaction a tr es q with h1 | ⟨_, h1⟩
  · rw [h1, h]
  · exact h1

/-- An arrival that acknowledges new data, or that does not pass the fast
retransmit entry test, gives NewReno's recovery end no new value: it keeps the
end or clears it. -/
theorem newRenoRecoveryEnd_received_sub (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore)
    (mid : acksNew a (proj tr) x = true ∨ entersFastRecovery a tr x = false) :
    ∀ e, newRenoRecoveryEnd a (tr ++ [.received x m]) = some e →
      newRenoRecoveryEnd a tr = some e := by
  intro e he
  rw [newRenoRecoveryEnd_snoc_received] at he
  by_cases hack : acksNew a (proj tr) x = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hack)] at he
    cases hb : newRenoRecoveryEnd a tr with
    | none => rw [hb] at he; simp at he
    | some e0 =>
      rw [hb] at he
      dsimp only at he
      split at he
      · cases he
      · exact he
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hack)] at he
    have hno : entersFastRecovery a tr x = false := by
      rcases mid with h1 | h1
      · exact absurd h1 hack
      · exact h1
    have hc : ¬ (((newRenoRecoveryEnd a tr).isNone && (lossEpisode a tr).1.isNone &&
        isDuplicateAck a (proj tr) x && decide (dupAcks a tr = 2)) = true) := by
      intro hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      simp [entersFastRecovery, h1, h2, h3, h4] at hno
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at he
    exact he

/-- A first or second duplicate does not pass the fast retransmit entry test. -/
theorem noEnter_of_lt (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (h : dupAcks a tr < 2) :
    entersFastRecovery a tr x = false := by
  unfold entersFastRecovery
  have : decide (dupAcks a tr = 2) = false := by simp only [decide_eq_false_iff_not]; omega
  simp [this]

/-- `loss` with no loss episode open after the step: a loss detection among the
reactions would leave one open. -/
theorem loss_of_noEp {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (noEp : (lossEpisode inc'.agreed (entries inc'.log)).1 = none)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      row'.congestion.recover.val + 1 = row.send.max.val := by
  intro hloss _
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have hs := lossEpisode_isSome_of_lossDetected inc.agreed
    (entries inc.log ++ [.received x m]) es react hloss
  rw [← hlog, ← agreed, noEp] at hs
  cases hs

/-- `loss` with a loss episode already open after the arrival (a partial ACK in
fast recovery): the reactions keep NewReno's end, which the arrival only kept or
cleared, so an end at SND.MAX is the old end, `recover` + 1. -/
theorem loss_of_open {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (hf : HasFourTuple row.state) (hsyn : row.send.iss.val < row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (recover : row'.congestion.recover = row.congestion.recover)
    (mid : acksNew inc.agreed (proj (entries inc.log)) x = true ∨
      entersFastRecovery inc.agreed (entries inc.log) x = false)
    (hopen : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1.isSome = true)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      row'.congestion.recover.val + 1 = row.send.max.val := by
  intro _ hend
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  rw [agreed, hlog, newRenoRecoveryEnd_append_reaction_open _ _ es react hopen] at hend
  obtain ⟨hold, _⟩ := h.newreno_sync hf hsyn
  obtain ⟨hE, h1, h2⟩ := hold _ (newRenoRecoveryEnd_received_sub _ _ x m mid _ hend)
  rw [recover]
  rcases h2 with h2 | ⟨_, _, _⟩
  · by_contra hne
    exact ofNat_ne_of_lt (Nat.lt_of_le_of_ne h2 hne) (by omega) hE.symm
  · exact absurd hE (ofNat_ne_of_lt (by omega) (by omega))

/-- **An ACK of new data outside a recovery entry** (partial or full ACK).
`row` and `inc` are the row and its incarnation before the arrival, `row'` and `inc'`
after it. The send-state premises are `snd_sync` of the two rows (the log's
reaction entries keep the send state); the native ones are the advance of
`arrive.rs` `advance_una_inner` with `open_ack` or CUBIC's new ACK, which keep
`recover`; `loss` comes from `loss_of_noEp` or `loss_of_open`. -/
theorem adv_syncs {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hiss : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hiss' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).iss.isSome = true)
    (hnxt' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hack : acksNew inc.agreed (proj (entries inc.log)) x = true)
    (adv : row.send.una.val < row'.send.una.val) (una_le : row'.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover = row.congestion.recover)
    (since : row'.send.una.val < row'.send.max.val → row'.retrans.retry_since.val = x.t)
    (count : row'.send.una.val < row'.send.max.val → row'.retrans.retransmissions.val = 0)
    (loss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      row'.congestion.recover.val + 1 = row.send.max.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val)) ∧
    (HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val) ∧
    (HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.retry_since.val ∧
      row'.retrans.retransmissions.val =
        min (retransmissionTimeouts inc'.agreed (entries inc'.log)
          (UInt32.ofNat row'.send.una.val)) U8.max) ∧
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) := by
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have mono : row.send.una.val ≤ row'.send.una.val := Nat.le_of_lt adv
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- NewReno's recovery end
    refine newreno_sync_received h four' hu hu' hnxt hnxt' mono una_le flight iss smax
      (Or.inl recover) ?_ loss (fun hidle _ => absurd hidle (by omega)) agreed log react
    intro _ _ hdup _
    rw [acksNew_false_of_duplicate hdup] at hack
    cases hack
  · -- Limited Transmit: an ACK of new data resets the spec's count
    intro _ _ _ _
    have hls : limitedSent inc'.agreed (entries inc'.log) =
        limitedSent inc.agreed (entries inc.log ++ [.received x m]) := by
      rw [agreed, hlog, append_reaction_of_snoc _ (limitedSent_snoc_reaction inc.agreed) _ _ react]
    rw [hls]
    unfold limitedSent
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hack]
  · -- the RTO origin restarts at the arrival
    intro _ hlt
    rw [smax] at hlt
    have hold : row.send.una.val < row.send.max.val := Nat.lt_trans adv hlt
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
        some (UInt32.ofNat row.send.una.val) := by
      unfold earliestOutstanding
      dsimp only
      rw [hiss, hu, hnxt]
      simp [ofNat_ne_of_lt hold (by omega)]
    have after : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
        some (UInt32.ofNat row'.send.una.val) := by
      unfold earliestOutstanding
      dsimp only
      rw [hiss', hu', hnxt']
      simp [ofNat_ne_of_lt hlt (by omega)]
    exact retrans_origin_sync_advance before after
      (Ne.symm (ofNat_ne_of_lt adv (by omega))) (since (by rw [smax]; exact hlt))
      (count (by rw [smax]; exact hlt)) agreed log react
  · -- the post-RTO RecoveryPoint
    exact rto_sync_received h four' hu hu' mono una_le flight iss smax (fun _ => recover)
      agreed log react

/-- The oldest outstanding octet from the send state of a row with data in
flight. -/
theorem earliest_of_snd {a : Agreed} {p : List Event} {una smax : Nat}
    (hiss : (sndState a p).iss.isSome = true) (hu : (sndState a p).una = UInt32.ofNat una)
    (hnxt : (sndState a p).nxt = UInt32.ofNat smax) (hlt : una < smax)
    (hb : smax - una < 4294967296) :
    earliestOutstanding a p = some (UInt32.ofNat una) := by
  unfold earliestOutstanding
  dsimp only
  rw [hiss, hu, hnxt]
  simp [ofNat_ne_of_lt hlt hb]

/-- **An arrival that acknowledges nothing new and starts no fast retransmit**
(a first or second duplicate ACK, `noEnter_of_lt`, or a window update). SND.UNA,
ISS, SND.MAX and `recover` are kept; the RTO origin follows
`retrans_origin_sync_same` (`zw`, `same`: the native stall restart under a zero
window, else kept) and the Limited Transmit count `limited_sync_received` (`est`,
`limited`); `loss` comes from `loss_of_noEp` or `loss_of_open`. -/
theorem dup_syncs {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hiss : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hiss' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).iss.isSome = true)
    (hnxt' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (noEnter : entersFastRecovery inc.agreed (entries inc.log) x = false)
    (una : row'.send.una = row.send.una) (una_le : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover = row.congestion.recover)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (zw : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
      row'.retrans.retry_since.val = x.t ∧ row'.retrans.retransmissions.val = 0)
    (same : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
      row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions)
    (est : established inc'.agreed inc'.proto = true →
      established inc.agreed inc.proto = true ∨ limitedSent inc.agreed (entries inc.log) = 0)
    (limited : row.send_cold.limited_sent.val ≤ row'.send_cold.limited_sent.val ∨
      3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
      (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true)
    (loss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      row'.congestion.recover.val + 1 = row.send.max.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val)) ∧
    (HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val) ∧
    (HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.retry_since.val ∧
      row'.retrans.retransmissions.val =
        min (retransmissionTimeouts inc'.agreed (entries inc'.log)
          (UInt32.ofNat row'.send.una.val)) U8.max) ∧
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) := by
  have mono : row.send.una.val ≤ row'.send.una.val := by rw [una]
  have una_le' : row'.send.una.val ≤ row.send.max.val := by rw [una]; exact una_le
  refine ⟨?_, limited_sync_received h four' est limited agreed log react, ?_, ?_⟩
  · -- NewReno's recovery end: kept, no entry
    refine newreno_sync_received h four' hu hu' hnxt hnxt' mono una_le' flight iss smax
      (Or.inl recover) ?_ loss (fun _ hf => Or.inl (recovery ▸ hf)) agreed log react
    intro hn hep hdup hd2
    simp [entersFastRecovery, hn, hep, hdup, hd2] at noEnter
  · -- the RTO origin is kept (or restarts under a zero window)
    intro hf hlt
    rw [smax, una] at hlt
    rw [una] at hu'
    exact retrans_origin_sync_same h four' hlt
      (earliest_of_snd hiss hu hnxt hlt (by omega))
      (earliest_of_snd hiss' hu' hnxt' hlt (by omega)) una zw same agreed log react hf
  · -- the post-RTO RecoveryPoint
    exact rto_sync_received h four' hu hu' mono una_le' flight iss smax (fun _ => recover)
      agreed log react

/-- With no NewReno recovery end standing, `recover` lies below SND.UNA: the
fast retransmit entry test needs no end. -/
theorem guard_of_enter {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx}
    (h : RowRecovery row inc) (hf : HasFourTuple row.state)
    (hsyn : row.send.iss.val < row.send.max.val)
    (enter : entersFastRecovery inc.agreed (entries inc.log) x = true) :
    row.congestion.recover.val + 1 < row.send.una.val := by
  have hn : newRenoRecoveryEnd inc.agreed (entries inc.log) = none := by
    simp only [entersFastRecovery, Bool.and_eq_true, Option.isNone_iff_eq_none] at enter
    exact enter.2
  exact (h.newreno_sync hf hsyn).2 hn

/-- **A recovery entry on an arrival that acknowledges nothing new**: the third
duplicate ACK passing the fast retransmit entry test (RFC 5681 section 3.2, RFC
6582 section 3.2 step 1), or a SACK loss entry, a loss detection among the
reactions with no episode open after the arrival (RFC 6675 section 5, native
`enter_sack_recovery`, which needs `recover` below SND.UNA). Native `recover`
becomes SND.MAX - 1 (`duplicate` with `Resend::First`, `enter_sack_recovery`),
which is NewReno's end at SND.MAX. The Limited Transmit clause holds vacuously:
the third duplicate or the open episode. -/
theorem enter_syncs {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hiss : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hiss' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).iss.isSome = true)
    (hnxt' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hack : acksNew inc.agreed (proj (entries inc.log)) x = false)
    (entry : entersFastRecovery inc.agreed (entries inc.log) x = true ∨
      ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
        (∃ t y, Entry.lossDetected t y ∈ es) ∧
        row.congestion.recover.val < row.send.una.val))
    (una : row'.send.una = row.send.una) (una_le : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (zw : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
      row'.retrans.retry_since.val = x.t ∧ row'.retrans.retransmissions.val = 0)
    (same : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
      row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val)) ∧
    (HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val) ∧
    (HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.retry_since.val ∧
      row'.retrans.retransmissions.val =
        min (retransmissionTimeouts inc'.agreed (entries inc'.log)
          (UInt32.ofNat row'.send.una.val)) U8.max) ∧
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) := by
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have mono : row.send.una.val ≤ row'.send.una.val := by rw [una]
  have una_le' : row'.send.una.val ≤ row.send.max.val := by rw [una]; exact una_le
  have hmidNxt : (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).nxt =
      UInt32.ofNat row.send.max.val := by
    rw [proj_snoc_received]; exact hnxt'
  -- NewReno's end is at SND.MAX after the step
  have hend : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
      some (UInt32.ofNat row.send.max.val) := by
    rw [agreed, hlog]
    rcases entry with henter | ⟨hnone, hl, _⟩
    · have hmid : newRenoRecoveryEnd inc.agreed (entries inc.log ++ [.received x m]) =
          some (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).nxt := by
        rw [hmidNxt, newRenoRecoveryEnd_snoc_received, hack, ← hnxt]
        have hc : ((newRenoRecoveryEnd inc.agreed (entries inc.log)).isNone &&
            (lossEpisode inc.agreed (entries inc.log)).1.isNone &&
            isDuplicateAck inc.agreed (proj (entries inc.log)) x &&
            decide (dupAcks inc.agreed (entries inc.log) = 2)) = true := by
          simp only [entersFastRecovery, Bool.and_eq_true] at henter
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := henter
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨h4, h3⟩, h1⟩, h2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rw [newRenoRecoveryEnd_append_reaction_atNxt _ _ es react hmid, hmidNxt]
    · rw [newRenoRecoveryEnd_append_reaction_loss _ _ es react hnone hl, hmidNxt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- NewReno's recovery end moved to SND.MAX with `recover`
    exact newreno_sync_received h four' hu hu' hnxt hnxt' mono una_le' flight iss smax
      (Or.inr ⟨recover, hend⟩) (fun _ _ _ _ => recover) (fun _ _ => recover) (fun _ _ => Or.inr recover)
      agreed log react
  · -- Limited Transmit: the third duplicate or the open episode
    intro _ _ hep hdup
    exfalso
    rcases entry with henter | ⟨_, hl, _⟩
    · simp only [entersFastRecovery, Bool.and_eq_true, decide_eq_true_eq] at henter
      obtain ⟨⟨⟨hd, h2⟩, _⟩, _⟩ := henter
      rw [agreed, hlog, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ react,
        dupAcks_snoc_received, hack, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true hd), h2] at hdup
      omega
    · have hs := lossEpisode_isSome_of_lossDetected inc.agreed
        (entries inc.log ++ [.received x m]) es react hl
      rw [← hlog, ← agreed, hep] at hs
      cases hs
  · -- the RTO origin is kept (or restarts under a zero window)
    intro hf hlt
    rw [smax, una] at hlt
    rw [una] at hu'
    exact retrans_origin_sync_same h four' hlt
      (earliest_of_snd hiss hu hnxt hlt (by omega))
      (earliest_of_snd hiss' hu' hnxt' hlt (by omega)) una zw same agreed log react hf
  · -- the post-RTO RecoveryPoint: none stands at an entry
    intro hf hsyn
    have hsyn0 : row.send.iss.val < row.send.max.val := by rw [← iss, ← smax]; exact hsyn
    have hguard : row.congestion.recover.val < row.send.una.val := by
      rcases entry with henter | ⟨_, _, hg⟩
      · have := guard_of_enter h (four' hf) hsyn0 henter
        omega
      · exact hg
    refine rto_sync_received h four' hu hu' mono una_le' flight iss smax ?_ agreed log react hf hsyn
    intro hrp
    exfalso
    cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
    | none => exact hrp hr0
    | some rp =>
      have := (h.rto_sync (four' hf) hsyn0 rp hr0).2.1
      omega

private theorem lt32_ofNat_ae {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- **An ACK of new data that also starts SACK loss recovery** (arm (AE)):
`accept_ack` (arrive.rs:1440-1480) runs `enter_sack_recovery` after
`advance_una_inner` whenever SND.UNA <= SEG.ACK <= SND.MAX, so SND.UNA moves and
native `recover` becomes SND.MAX - 1 (RFC 6675 section 5); the guard of
`enter_sack_recovery` puts the old `recover` below the new SND.UNA. NewReno's end
is at SND.MAX after the step (the loss detection opens the episode); the Limited
Transmit clause holds vacuously (the episode is open); the RTO origin restarts at
the arrival as in `adv_syncs`; a post-RTO RecoveryPoint standing before the
arrival is `recover` + 1 <= the new SND.UNA, so the arrival's ACK of new data
clears it (`rtoRecoveryPoint_snoc_received`) and none stands after the step. -/
theorem adv_enter_syncs {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hiss : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hiss' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).iss.isSome = true)
    (hnxt' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hack : acksNew inc.agreed (proj (entries inc.log)) x = true)
    (adv : row.send.una.val < row'.send.una.val) (una_le : row'.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (since : row'.send.una.val < row'.send.max.val → row'.retrans.retry_since.val = x.t)
    (count : row'.send.una.val < row'.send.max.val → row'.retrans.retransmissions.val = 0)
    (entry : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
      (∃ t y, Entry.lossDetected t y ∈ es) ∧ row.congestion.recover.val < row'.send.una.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val)) ∧
    (HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val) ∧
    (HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.retry_since.val ∧
      row'.retrans.retransmissions.val =
        min (retransmissionTimeouts inc'.agreed (entries inc'.log)
          (UInt32.ofNat row'.send.una.val)) U8.max) ∧
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) := by
  obtain ⟨hnone, hl, hlt⟩ := entry
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have mono : row.send.una.val ≤ row'.send.una.val := Nat.le_of_lt adv
  have hmidNxt : (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).nxt =
      UInt32.ofNat row.send.max.val := by
    rw [proj_snoc_received]; exact hnxt'
  have hend : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
      some (UInt32.ofNat row.send.max.val) := by
    rw [agreed, hlog, newRenoRecoveryEnd_append_reaction_loss _ _ es react hnone hl, hmidNxt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- NewReno's recovery end moved to SND.MAX with `recover`
    exact newreno_sync_received h four' hu hu' hnxt hnxt' mono una_le flight iss smax
      (Or.inr ⟨recover, hend⟩) (fun _ _ _ _ => recover) (fun _ _ => recover) (fun _ _ => Or.inr recover)
      agreed log react
  · -- Limited Transmit: the loss detection leaves the episode open
    intro _ _ hep _
    exfalso
    have hs := lossEpisode_isSome_of_lossDetected inc.agreed
      (entries inc.log ++ [.received x m]) es react hl
    rw [← hlog, ← agreed, hep] at hs
    cases hs
  · -- the RTO origin restarts at the arrival
    intro _ hlt'
    rw [smax] at hlt'
    have hold : row.send.una.val < row.send.max.val := Nat.lt_trans adv hlt'
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
        some (UInt32.ofNat row.send.una.val) :=
      earliest_of_snd hiss hu hnxt hold (by omega)
    have after : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
        some (UInt32.ofNat row'.send.una.val) :=
      earliest_of_snd hiss' hu' hnxt' hlt' (by omega)
    exact retrans_origin_sync_advance before after
      (Ne.symm (ofNat_ne_of_lt adv (by omega))) (since (by rw [smax]; exact hlt'))
      (count (by rw [smax]; exact hlt')) agreed log react
  · -- the post-RTO RecoveryPoint: one standing before is cleared by the arrival
    intro hf hsyn rp hrp
    have hsyn0 : row.send.iss.val < row.send.max.val := by rw [← iss, ← smax]; exact hsyn
    rw [agreed, hlog, append_reaction_of_snoc _ (rtoRecoveryPoint_snoc_reaction inc.agreed) _ _ react,
      rtoRecoveryPoint_snoc_received, proj_snoc_received] at hrp
    cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
    | none => rw [hr0] at hrp; cases hrp
    | some r0 =>
      rw [hr0] at hrp
      dsimp only at hrp
      obtain ⟨hE, h1, h2⟩ := h.rto_sync (four' hf) hsyn0 r0 hr0
      have hc : (acksNew inc.agreed (proj (entries inc.log)) x &&
          le32 r0 (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una) = true := by
        rw [hack, hE, hu', Bool.true_and]
        unfold le32
        by_cases heq : row.congestion.recover.val + 1 = row'.send.una.val
        · rw [heq]; simp
        · rw [lt32_ofNat_ae (by omega) (by omega), Bool.or_true]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hrp
      cases hrp

/-! ## The spec facts behind `loss`

`loss_of_noEp` needs no loss episode open after the step; `loss_of_open` needs
one open after the arrival. -/

/-- The congestion records of a record's connection log, from the host reads
(the log's endpoint trace). -/
theorem congestionRecords_of_hostReads {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hnm : nm ∈ names (toHostLog l)) (hinc : inc ∈ cs nm) :
    ∃ net, CongestionRecordsOk (tcpLocalConfigOf rb key) tcpEndpointConfig.rto net inc.agreed
      (entries inc.log) := by
  obtain ⟨net, -, -, htr⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc
  exact ⟨net, htr.congestion_records⟩

/-- **No loss episode is open on a row outside fast recovery.** Once the
connection is established, `cong_sync` reads fast recovery as an open episode
(or NewReno recovery); before it, the log has no loss episode
(`lossEpisode_none_before_establishment`: a FIN-WAIT-1 or CLOSING row whose SYN
is not yet acknowledged). -/
theorem noEp_of_cong {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hf : HasFourTuple row.state)
    (records : CongestionRecordsOk lcfg p net inc.agreed (entries inc.log))
    (notFast : established inc.agreed inc.proto = true → row.congestion.recovery ≠ .Fast) :
    (lossEpisode inc.agreed (entries inc.log)).1 = none := by
  cases hest : established inc.agreed inc.proto with
  | true =>
    obtain ⟨-, -, -, -, -, o6, -⟩ := hm.cong_sync hf hest
    cases hl : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep =>
      exact absurd (o6.mpr (Or.inr (by rw [hl]; rfl))) (notFast hest)
  | false =>
    exact TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records hest
      hm.no_pending_obl

/-- On a same or old ACK, a SACK entry starts from an empty episode and
opens one through the receive's loss detection. -/
theorem same_ack_sack_entry_log {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (records : CongestionRecordsOk lcfg p net inc.agreed (entries inc.log))
    (matchedAfter : RowMatchesInc lwB lwE l' nm' row' inc') (fourAfter : HasFourTuple row'.state)
    (establishedAfter : established inc'.agreed inc'.proto = true)
    (idle : row.congestion.recovery = .None) (fast : row'.congestion.recovery = .Fast)
    (sameAck : acksNew inc.agreed inc.proto x = false)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es) :
    (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
    (∃ t y, Entry.lossDetected t y ∈ es) := by
  have before : (lossEpisode inc.agreed (entries inc.log)).1 = none :=
    noEp_of_cong matched four records (fun _ entered => by rw [idle] at entered; cases entered)
  have received : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none := by
    rw [lossEpisode_fst_snoc_received_old _ _ _ _ sameAck]
    exact before
  exact ⟨received, lossDetected_of_fast_after_receive matchedAfter fourAfter establishedAfter
    fast agreed log received⟩

#print axioms same_ack_sack_entry_log

/-- An arrival whose SND.UNA stays below an open episode's recover point
keeps the episode (RFC 6582 section 3.2 step 3, a partial ACK). -/
theorem lossEpisode_open_of_partial (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    {ep : LossEpisode} (hep : (lossEpisode a tr).1 = some ep)
    (hpart : le32 ep.recover (sndState a (proj tr ++ [.received x])).una = false) :
    (lossEpisode a (tr ++ [.received x m])).1 = some ep := by
  unfold lossEpisode at hep ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split
  · rename_i e he
    rw [hep] at he
    obtain rfl := Option.some.inj he
    rw [proj_snoc_received, hpart, Bool.false_and,
      ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    exact hep
  · simp_all

/-- **The episode stays open on a partial ACK** (`loss_of_open`'s `hopen`): an
established row in an open episode, with the new SND.UNA at or below `recover`,
the episode's recover point less one (`cong_sync`). -/
theorem hopen_of_partial {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hf : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (mono : row.send.una.val ≤ row'.send.una.val)
    (hpart : row'.send.una.val ≤ row.congestion.recover.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826) :
    (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1.isSome = true := by
  obtain ⟨ep, hep'⟩ := Option.isSome_iff_exists.mp hep
  obtain ⟨-, -, -, -, -, -, -, o8, -⟩ := hm.cong_sync hf hest
  obtain ⟨hrec, -, -, h2, -⟩ := o8 ep hep'
  rw [lossEpisode_open_of_partial inc.agreed (entries inc.log) x m hep' (by
    rw [hu', hrec]
    exact TcpLayerTopDataProcPos.le32_ofNat_false (by omega) (by omega))]
  rfl

end TcpLayerTopRowRecoveryAck
