import TcpLayerTopRowRecovery

/-! # The ACK-stage arms of `RowRecovery` (`TcpLayerTopRowRecoveryAck`)

The recovery facts of a processed open row (ESTABLISHED, FIN-WAIT-1/2,
CLOSE-WAIT, CLOSING, LAST-ACK) after its ACK stage, one arm per native ACK
case, against the log `entries inc.log ++ .received x m :: es` with reaction
entries `es` (`ProcOut.burst` with `reaction_of_react`).

* `adv_syncs`: arm (a), an ACK of new data outside fast recovery that opens no
  loss episode (RFC 5681 section 3.1, RFC 6298 section 5.3). NewReno's
  recovery end, the Limited Transmit count, the RTO origin and the post-RTO
  RecoveryPoint of the row after the ACK, from the old row's and the native
  facts of the arm: SND.UNA moves forward within SND.MAX, ISS, SND.MAX and
  `recover` are kept, the stall restarts at the arrival with no expiries
  counted, and the log opens no loss episode.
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

/-- **Arm (a): an ACK of new data outside fast recovery that opens no loss episode.**
`row` and `inc` are the row and its incarnation before the arrival, `row'` and `inc'`
after it. The send-state premises are `snd_sync` of the two rows (the log's
reaction entries keep the send state); the native ones are the advance of
`arrive.rs` `advance_una_inner` with `open_ack` or CUBIC's new ACK, which keep
`recover`, and `noEp` is the processed row's `cong_sync` with a recovery mode that
is not fast recovery. -/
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
    (since : row'.send.una.val < row'.send.max.val → row'.retrans.una_since.val = x.t)
    (count : row'.send.una.val < row'.send.max.val → row'.retrans.retransmissions.val = 0)
    (noEp : (lossEpisode inc'.agreed (entries inc'.log)).1 = none)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val)) ∧
    (HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val) ∧
    (HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.una_since.val ∧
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
      (Or.inl recover) ?_ ?_ agreed log react
    · intro _ _ hdup _
      rw [acksNew_false_of_duplicate hdup] at hack
      cases hack
    · intro hloss _
      have hs := lossEpisode_isSome_of_lossDetected inc.agreed
        (entries inc.log ++ [.received x m]) es react hloss
      rw [← hlog, ← agreed, noEp] at hs
      cases hs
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

end TcpLayerTopRowRecoveryAck
