import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Effect.Arrive.AdvanceUnaCubic
import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.Arrive.LeftHandshakeEdge
import TcpLayer.Effect.Arrive.RecoveryAcked

/-! # The scoreboard after an acknowledgment of new data (`advance_una_inner_sacked`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerArrive

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)} {eceBlock : Bool}

private theorem refresh_sacked (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok next) :
    next.sacked = row.sacked := by
  obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask iR iM eR eM _ _ run
  rfl

private theorem sample_sacked {una : U64}
    (run : arrive.Conn.sample_from_ack iR iM eR eM row stamps una ack = ok next) : next.sacked = row.sacked := by
  obtain ⟨_, _, _, same⟩ := sample_from_ack_changes iR iM eR eM _ _ _ _ _ run
  rw [same]

private theorem round_sacked (run : arrive.Conn.ep_round_ack iR iM eR eM row ack = ok next) :
    next.sacked = row.sacked := by
  obtain ⟨_, rfl⟩ := ep_round_ack_result iR iM eR eM _ _ _ run
  rfl

private theorem finish_sacked (run : arrive.Conn.finish_fast_recovery iR iM eR eM row ack = ok next) :
    next.sacked = row.sacked := by
  obtain ⟨_, rfl, -⟩ := finish_fast_recovery_result iR iM eR eM _ _ _ run
  rfl

private theorem recovery_acked_sacked (run : arrive.Conn.recovery_acked iR iM eR eM row = ok next) :
    next.sacked = row.sacked := by
  cases (recovery_acked_effect iR iM eR eM _ _).mp run with
  | sack _ _ run => obtain ⟨_, _, _, rfl, -⟩ := sack_recovery_changes iR iM eR eM _ _ run; rfl
  | _ => rfl

private theorem recovery_ack_sacked {acked : U64}
    (run : arrive.Conn.recovery_ack iR iM eR eM row acked ack = ok next) : next.sacked = row.sacked := by
  obtain ⟨_, _, _, -, -, repaired, stays, ends⟩ := recovery_ack_steps iR iM eR eM _ _ _ _ run
  have kept := recovery_acked_sacked repaired
  by_cases past : row.incarnation.congestion.recover.val < ack.val
  · obtain ⟨_, _, rfl⟩ := ends past
    exact kept
  · rwa [stays past]

private theorem count_sacked {una acked : U64} (step : AdvanceUnaColdPlainCc iR iM eR eM row una ack acked next) :
    next.sacked = row.sacked := by
  cases step with
  | reno => rfl
  | cubic _ run => rw [((advance_una_cubic_effect iR iM eR eM _ _ _ _ _).mp run).frame]

private theorem loss_end_sacked (row : conn.Conn B E) : (advanceUnaColdClearPrevLoss row ack).sacked = row.sacked := by
  unfold advanceUnaColdClearPrevLoss
  split <;> rfl

private theorem cold_sacked {una acked : U64}
    (run : arrive.Conn.advance_una_cold iR iM eR eM row una ack acked stamps eceBlock = ok next) :
    assemble.Runs.prune_below eR eM row.sacked ack = ok next.sacked := by
  have start {cleared sampled : conn.Conn B E} {pruned : assemble.Runs E}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM row = ok cleared)
      (prune : assemble.Runs.prune_below eR eM cleared.sacked ack = ok pruned)
      (sample : arrive.Conn.sample_from_ack iR iM eR eM (advanceUnaColdPreSample cleared ack pruned) stamps una ack =
        ok sampled) : assemble.Runs.prune_below eR eM row.sacked ack = ok sampled.sacked := by
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    rw [sample_sacked sample]
    exact prune
  cases (advance_una_cold_effect iR iM eR eM _ _ _ _ _ _ _).mp run with
  | ece_fast_exit clear prune sample _ _ round _ finish refresh =>
    rw [refresh_sacked refresh, finish_sacked finish]
    exact (start clear prune sample).trans (congrArg ok (round_sacked round).symm)
  | ece_fast_stay clear prune sample _ _ round _ _ repaired refresh =>
    rw [refresh_sacked refresh, recovery_acked_sacked repaired]
    exact (start clear prune sample).trans (congrArg ok (round_sacked round).symm)
  | ece_not_fast clear prune sample _ _ refresh =>
    rw [refresh_sacked refresh, loss_end_sacked]
    have kept := start clear prune sample
    exact kept
  | plain_fast clear prune sample _ _ round count repaired tail refresh =>
    rw [start clear prune sample, refresh_sacked refresh]
    have kept := (recovery_acked_sacked repaired).trans ((count_sacked count).trans (round_sacked round))
    cases tail with
    | finish _ finish => rw [finish_sacked finish, kept]
    | stay => rw [kept]
  | plain_not_fast clear prune sample _ _ count refresh =>
    rw [refresh_sacked refresh, loss_end_sacked, count_sacked count]
    exact start clear prune sample

/-- An acknowledgment of new data drops the runs below it, or, with nothing cold on the row, leaves the scoreboard. -/
theorem advance_una_inner_sacked
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps eceBlock = ok next) :
    next.sacked = row.sacked ∨ assemble.Runs.prune_below eR eM row.sacked ack = ok next.sacked := by
  have counted {issNext acked : U64} {buffer : ring.Ring B} {edged out : conn.Conn B E}
      (edge : AdvanceUnaHandshake iR iM eR eM row issNext ack buffer edged)
      (step : AdvanceUnaCongestion iR iM eR eM row edged ack acked stamps eceBlock out) :
      out.sacked = row.sacked ∨ assemble.Runs.prune_below eR eM row.sacked ack = ok out.sacked := by
    have same : edged.sacked = row.sacked := by
      cases edge with
      | left_edge _ run => cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp run <;> rfl
      | past_edge => rfl
    rw [← same]
    cases step with
    | cold _ run => exact .inr (cold_sacked run)
    | fast _ _ sample _ run => exact .inl ((recovery_ack_sacked run).trans (sample_sacked sample))
    | open_ack _ _ sample =>
      have kept := sample_sacked sample
      exact .inl kept
  cases (advance_una_inner_effect iR iM eR eM _ _ _ _ _).mp run with
  | all_acked _ _ _ _ _ edge count _ _ timer | in_flight _ _ _ _ _ edge count _ _ _ timer =>
    obtain ⟨set⟩ := timer
    rw [conn.Conn.set_retransmit_eq] at set
    obtain rfl := Library.ok_inj set
    have kept := counted edge count
    exact kept

end TcpLayerArrive
