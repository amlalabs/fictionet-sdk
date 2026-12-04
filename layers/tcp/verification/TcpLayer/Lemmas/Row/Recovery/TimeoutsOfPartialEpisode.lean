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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Round.Spec.Episode
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopRowRecovery

theorem newRenoRecoveryEnd_snoc_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) :
    newRenoRecoveryEnd a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then
        match newRenoRecoveryEnd a tr with
        | some e =>
          if lt32 e (sndState a (proj tr ++ [.received x])).una then none
          else newRenoRecoveryEnd a tr
        | none => none
      else if (newRenoRecoveryEnd a tr).isNone && (lossEpisode a tr).1.isNone &&
          isDuplicateAck a (proj tr) x && decide (dupAcks a tr = 2) then
        some (sndState a (proj tr)).nxt
      else newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  all_goals rfl

/-- **NewReno's recovery end across an arrival.** The native ACK processing
keeps ISS and SND.MAX and moves SND.UNA forward with the spec's (within the
flight bound). Native `recover` moves (to SND.MAX - 1) exactly when the spec
end moves to SND.MAX: on the spec's fast retransmit entry test (`enter`), on
a loss detection that opens an episode (`loss`), and otherwise not
(`recover`). -/
theorem newreno_sync_received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (mono : row.send.una.val ≤ row'.send.una.val) (una_le : row'.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover = row.congestion.recover ∨
      (row'.congestion.recover.val + 1 = row.send.max.val ∧
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val)))
    (enter : newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      (lossEpisode inc.agreed (entries inc.log)).1 = none →
      isDuplicateAck inc.agreed (proj (entries inc.log)) x = true →
      dupAcks inc.agreed (entries inc.log) = 2 →
      row'.congestion.recover.val + 1 = row.send.max.val)
    (loss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      row'.congestion.recover.val + 1 = row.send.max.val)
    (fastKeep : row.send.una.val = row.send.max.val → row'.congestion.recovery = .Fast →
      row.congestion.recovery = .Fast ∨ row'.congestion.recover.val + 1 = row.send.max.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
  intro hf hsyn
  rw [iss, smax] at hsyn
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  obtain ⟨hold, holdNone⟩ := h.newreno_sync (four' hf) hsyn
  rw [smax]
  -- the value the end has after the arrival and its reactions
  have hfinal := newRenoRecoveryEnd_append_reaction inc.agreed (entries inc.log ++ [.received x m])
    es react
  rw [proj_snoc_received, hnxt'] at hfinal
  rw [← agreed, ← hlog] at hfinal
  -- an end that moved to SND.MAX moved native `recover` with it
  have atMax : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
      some (UInt32.ofNat row.send.max.val) → row'.congestion.recover.val + 1 = row.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row.send.max.val ∨
          (row'.send.una.val = row.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val) := by
    intro hend hr
    rw [hend, hr]
    refine ⟨fun e he => ?_, fun he => by cases he⟩
    cases he
    exact ⟨rfl, una_le, Or.inl (Nat.le_refl _)⟩
  rcases hfinal with hsame | ⟨hl, hmoved⟩
  swap
  · exact atMax hmoved (loss hl hmoved)
  rcases recover with hr | ⟨hr, hend⟩
  swap
  · exact atMax hend hr
  rw [hr, hsame, agreed, newRenoRecoveryEnd_snoc_received]
  by_cases hack : acksNew inc.agreed (proj (entries inc.log)) x = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hack)]
    cases hb : newRenoRecoveryEnd inc.agreed (entries inc.log) with
    | none =>
      have := holdNone hb
      exact ⟨fun e he => (by cases he), fun _ => by omega⟩
    | some e0 =>
      dsimp only
      obtain ⟨hE, h1, h2⟩ := hold e0 hb
      by_cases hlt : lt32 e0 (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        refine ⟨fun e he => (by cases he), fun _ => ?_⟩
        rw [hE, hu'] at hlt
        by_contra hge
        exact lt32_ofNat_le hlt (by omega) (by omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        refine ⟨fun e he => ?_, fun he => by cases he⟩
        cases he
        refine ⟨hE, ?_, (by
          have hrv := congrArg UScalar.val hr
          rcases h2 with h2 | ⟨h2a, h2b, h2c⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨by omega, by omega, fun hf => ?_⟩
            rcases fastKeep h2a hf with h | h
            · exact h2c h
            · omega)⟩
        by_contra hgt
        apply hlt
        rw [hE, hu']
        exact lt32_ofNat (by omega) (by omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hack)]
    have hsame' : row'.send.una.val = row.send.una.val := by
      by_contra hne
      apply hack
      unfold acksNew
      rw [hu, hu']
      exact lt32_ofNat (by omega) (by omega)
    by_cases hcond : ((newRenoRecoveryEnd inc.agreed (entries inc.log)).isNone &&
        (lossEpisode inc.agreed (entries inc.log)).1.isNone &&
        isDuplicateAck inc.agreed (proj (entries inc.log)) x &&
        decide (dupAcks inc.agreed (entries inc.log) = 2)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hnone, hep⟩, hdup⟩, hdup2⟩ := hcond
      have hr' := enter hnone hep hdup hdup2
      rw [hr] at hr'
      refine ⟨fun e he => ?_, fun he => by cases he⟩
      cases he
      refine ⟨by rw [hnxt, hr'], by omega, by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      refine ⟨fun e he => ?_, fun he => ?_⟩
      · obtain ⟨hE, h1, h2⟩ := hold e he
        exact ⟨hE, by omega, (by
        have hrv := congrArg UScalar.val hr
        rcases h2 with h2 | ⟨h2a, h2b, h2c⟩
        · exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, by omega, fun hf => ?_⟩
          rcases fastKeep h2a hf with h | h
          · exact h2c h
          · omega)⟩
      · have := holdNone he
        omega

/-- A nonzero timeout count still has the recovery end set by the timer. -/
theorem newRenoRecoveryEnd_of_timeouts (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    (count : 0 < retransmissionTimeouts a tr y) : newRenoRecoveryEnd a tr ≠ none := by
  induction tr using List.reverseRecOn with
  | nil => exact (Nat.lt_irrefl 0 count).elim
  | append_singleton pre e ih =>
    cases e with
    | timerExpired t =>
      have active : earliestRtoPosition a pre = some y := by
        by_contra no
        simp [retransmissionTimeouts_snoc_timeout, no] at count
      rw [newRenoRecoveryEnd_snoc_timer]
      unfold earliestRtoPosition at active
      cases out : earliestOutstanding a (proj pre) with
      | some first => simp
      | none =>
        cases origin : deferredRtoOrigin a pre with
        | some held => simp
        | none => simp [out, origin] at active
    | received x m =>
      have noAdvance : acksNew a (proj pre) x = false := by
        cases hx : acksNew a (proj pre) x
        · rfl
        · rw [timeouts_snoc_advancing_ack _ _ _ _ _ hx] at count
          omega
      have old := timeouts_before_snoc a pre (.received x m) y (fun _ => nofun) count
      simp [newRenoRecoveryEnd_snoc_received, noAdvance, ih old]
    | sent x m =>
      have old := timeouts_before_snoc a pre (.sent x m) y (fun _ => nofun) count
      rw [newRenoRecoveryEnd_snoc_sent]
      split
      · simp
      · exact ih old
    | _ =>
      all_goals
        have old : 0 < retransmissionTimeouts a pre y := by
          apply timeouts_before_snoc _ _ _ _ _ count
          intro _ impossible
          cases impossible
        unfold newRenoRecoveryEnd
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        first
        | exact ih old
        | dsimp only; split <;> first | exact ih old | simp

/-- Fast retransmit without SACK requires the recovery end of an earlier timeout to have cleared. -/
theorem fastRetransmitLoss_false_of_timeouts (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (lost oldest : UInt32) (count : 0 < retransmissionTimeouts a tr oldest) :
    fastRetransmitLoss a tr t lost = false := by
  cases loss : fastRetransmitLoss a tr t lost
  · rfl
  · unfold fastRetransmitLoss at loss
    split at loss
    · rename_i j x m trigger
      have prior := timeouts_before_received_trigger a tr oldest trigger count
      have endSet := newRenoRecoveryEnd_of_timeouts a _ oldest prior
      simp [entersFastRecovery, endSet] at loss
    · cases loss

/-- An active loss episode without SACK has no timeout count at the current stall. -/
theorem timeouts_of_partial_episode (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    (lossOk : LossDetectedOk a tr) (noSack : sackAgreed (proj tr) = false)
    (episode : (lossEpisode a tr).1.isSome = true) :
    retransmissionTimeouts a tr y = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    by_contra nonzero
    have count := Nat.pos_of_ne_zero nonzero
    have earlierOk : LossDetectedOk a pre := fun pe member =>
      lossOk pe (by rw [TcpLayerUser.prefixes_snoc]; exact List.mem_append_left _ member)
    have earlierNoSack : sackAgreed (proj pre) = false := by
      cases sack : sackAgreed (proj pre)
      · rfl
      · rw [TcpProtoSpec.SendStream.proj_append,
          TcpLayerTopRowSackMerge.sackAgreed_append sack] at noSack
        cases noSack
    have older (prior : (lossEpisode a pre).1.isSome = true) (noTimer : ∀ t, e ≠ .timerExpired t) :
        False := by
      have before := timeouts_before_snoc a pre e y noTimer count
      rw [ih earlierOk earlierNoSack prior] at before
      exact Nat.lt_irrefl 0 before
    cases e with
    | timerExpired t =>
      rw [lossEpisode_fst_snoc_timer] at episode
      cases episode
    | lossDetected t lost =>
      cases prior : (lossEpisode a pre).1 with
      | some ep => exact older (by rw [prior]; rfl) (fun _ => nofun)
      | none =>
        have permitted := lossOk (pre, .lossDetected t lost)
          (by rw [TcpLayerUser.prefixes_snoc]; simp)
        obtain ⟨-, evidence, -⟩ := permitted
        rcases evidence with ⟨sack, -⟩ | ⟨-, fast⟩ | ⟨already, -⟩
        · rw [earlierNoSack] at sack
          cases sack
        · have before := timeouts_before_snoc a pre (.lossDetected t lost) y (fun _ => nofun) count
          rw [fastRetransmitLoss_false_of_timeouts a pre t lost y before] at fast
          cases fast
        · rw [prior] at already
          cases already
    | sent x m =>
      apply older ?_ (fun _ => nofun)
      rwa [TcpLayerTopRoundSpec.lossEpisode_snoc_sent_fst] at episode
    | received x m =>
      apply older ?_ (fun _ => nofun)
      have noAdvance : acksNew a (proj pre) x = false := by
        cases moved : acksNew a (proj pre) x
        · rfl
        · rw [timeouts_snoc_advancing_ack _ _ _ _ _ moved] at count
          omega
      rwa [lossEpisode_fst_snoc_received_old _ _ _ _ noAdvance] at episode
    | _ =>
      all_goals
        apply older ?_ (by intro _ impossible; cases impossible)
        unfold lossEpisode at episode
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at episode
        exact episode

#print axioms newreno_sync_received
#print axioms timeouts_of_partial_episode
end TcpLayerTopRowRecovery
