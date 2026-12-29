import TcpLayer.Effect.Output.NextMss
import TcpLayer.Effect.Output.NextPathRetryHole
import TcpLayer.Effect.Output.PlanPathRetry
import TcpLayer.Lemmas.Emit.Plan.Source
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Lemmas.Sack.FirstAtUna
import TcpLayer.Lemmas.Sack.SendCursor

/-! # The text of a planned segment is not reported text (`plan_unsacked`)

A resend lies in a hole of the scoreboard. New text starts at SND.NXT, where the scoreboard holds nothing, and is cut
where the next run begins (RFC 2018 section 5, RFC 6675 section 4). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery (sacked Apart)
open TcpLayerTopEmitPlanText (TextSource plan_text_source)

set_option autoImplicit false

namespace TcpLayerSackInv

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {pl : output.Plan}

/-- The scoreboard `runs` holds no octet from `start` up to `stop`. -/
def Unsacked (lw : PoolProofs.Lawful eR eM) (runs : assemble.Runs E) (start stop : Nat) : Prop :=
  ∀ s, start ≤ s → s < stop → sacked (boardOf (lw.view runs.rows) runs.len) s = false

theorem Unsacked.of_hole {runs : assemble.Runs E} {from_ limit start stop : U64}
    (apart : Apart (boardOf (lw.view runs.rows) runs.len))
    (hole : assemble.Runs.first_hole eR eM runs from_ limit = ok (start, stop)) :
    Unsacked lw runs start.val stop.val := by
  rw [TcpLayerScoreboard.runs_first_hole_eq _ _ lw] at hole
  obtain ⟨-, first, last⟩ | ⟨-, -, -, ⟨-, -, free⟩ | ⟨first, last⟩⟩ :=
    TcpLayerScoreboard.first_hole_rfc _ _ _ _ _ _ hole apart
  · intro s low high; omega
  · exact free
  · intro s low high; omega

private theorem retry_hole_unsacked {flights : flight.Flight E} {runs : assemble.Runs E} {una edge mss start stop : U64}
    (apart : Apart (boardOf (lw.view runs.rows) runs.len))
    (found : output.next_path_retry_hole eR eM flights runs una edge mss = ok (some (start, stop))) :
    Unsacked lw runs start.val stop.val := by
  obtain ⟨-, loop⟩ := (TcpEffect.next_path_retry_hole_effect _ _ _ _ _ _ _ _).mp found
  have walk {state : TcpEffect.PathRetryHoleState} {out : Option (U64 × U64)}
      (loop : Loop.LoopWhile (TcpEffect.PathRetryHoleStep eR eM flights runs una edge mss) TcpEffect.PathRetryHoleDone
        state out)
      (before : ∀ hole ∈ state.2.2, Unsacked lw runs hole.1.val hole.2.val) :
      ∀ hole ∈ out, Unsacked lw runs hole.1.val hole.2.val := by
    induction loop with
    | done stops => cases stops; exact before
    | step next _ ih =>
      cases next with
      | no_packet => exact ih before
      | hit _ _ hole => exact ih fun _ same => by cases same; exact .of_hole apart hole
      | skip => exact ih before
  exact walk loop (fun _ none => nomatch none) _ rfl

private theorem lost_unsacked (board : SackBoardInv lw row)
    (planned : output.Conn.plan_lost iR iM eR eM row = ok (some pl)) :
    Unsacked lw row.sacked pl.seq.val (pl.seq.val + pl.text.val) := by
  match (TcpEffect.plan_lost_effect iR iM eR eM row (some pl)).mp planned with
  | .planned (hole_ok := hole) (hole_len_ok := span) (min_held_ok := held) (min_mss_ok := mss) (text_ok := text)
      (plan_ok := again) .. =>
    obtain ⟨seq, size⟩ := TcpEffect.plan_again_fields iR iM eR eM again
    have := Library.sub_val span
    have := TcpEffect.min64_val held
    have := TcpEffect.min64_val mss
    have := TcpEffect.min64_val text
    rw [seq, size]
    exact fun s low high => Unsacked.of_hole board.apart hole s low (by omega)

private theorem retry_unsacked (board : SackBoardInv lw row)
    (planned : output.Conn.plan_path_retry iR iM eR eM row = ok (some pl)) (text : 0 < pl.text.val) :
    Unsacked lw row.sacked pl.seq.val (pl.seq.val + pl.text.val) := by
  match (TcpEffect.plan_path_retry_effect iR iM eR eM row (some pl)).mp planned with
  | .no_hole (fin_plan := fin) .. =>
    obtain ⟨_, _, rfl, _⟩ := TcpLayerFlight.path_retry_fin_only_some fin
    exact absurd text (Nat.lt_irrefl 0)
  | .planned (hole_some := hole) (sub_ok := span) (avail_ok := held) (min_ok := size) (plan_ok := again) .. =>
    obtain ⟨seq, same⟩ := TcpEffect.plan_again_fields iR iM eR eM again
    have := Library.sub_val span
    have := TcpEffect.min64_val held
    have := TcpEffect.min64_val size
    simp only [TcpLayerFlight.path_retry_data_seq, TcpLayerFlight.path_retry_data_text, seq, same]
    exact fun s low high => retry_hole_unsacked board.apart hole s low (by omega)

/-- With HighRxt at or below SND.UNA the first resend starts at SND.UNA and ends where reported text begins. -/
private theorem first_unsacked (board : SackBoardInv lw row)
    (planned : output.Conn.plan_first iR iM eR eM row = ok (some pl))
    (unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (rxt : row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.send_cold.rxt.val ≤ row.incarnation.send.una.val) :
    Unsacked lw row.sacked pl.seq.val (pl.seq.val + pl.text.val) := by
  intro s low high
  obtain ⟨-, ends, -, ⟨-, -, -, -, first, one⟩ | holes⟩ :=
    TcpLayerSackRecovery.plan_first_rfc _ _ _ _ lw row pl planned board.apart unaMax
  · rw [first] at low high
    obtain rfl : s = row.incarnation.send.una.val := by omega
    exact board.unsacked_at_una
  · by_cases empty : row.sacked.len.val = 0
    · exact sacked_empty empty s
    by_cases out : row.incarnation.send.una.val < row.incarnation.send.max.val
    · have := rxt out
      exact ((holes (Nat.pos_of_ne_zero empty)).1 _ (by omega) out board.unsacked_at_una).2.2.2 s low high
    · refine List.any_eq_false.mpr fun run member inside => ?_
      have above := board.above run member
      simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
      omega

private theorem next_unsacked (board : SackBoardInv lw row) (cursor : SendCursor lw row) {mss : U64}
    (size : output.Conn.next_mss iR iM eR eM row = ok mss) :
    Unsacked lw row.sacked row.incarnation.send.next.val (row.incarnation.send.next.val + mss.val) := by
  -- The hole that begins at SND.NXT ends at `stop`: no octet from SND.NXT up to there is held.
  have ahead {start stop : U64} (hole : assemble.Runs.first_hole eR eM row.sacked row.incarnation.send.next
      row.incarnation.send.max = ok (start, stop)) :
      Unsacked lw row.sacked row.incarnation.send.next.val stop.val := by
    intro s low high
    by_cases past : row.incarnation.send.max.val ≤ s
    · exact board.unsacked_at_max past
    refine Unsacked.of_hole board.apart hole s ?_ high
    rw [TcpLayerScoreboard.runs_first_hole_eq _ _ lw] at hole
    obtain ⟨over, -⟩ | ⟨inside, -, passed, -⟩ :=
      TcpLayerScoreboard.first_hole_rfc _ _ _ _ _ _ hole board.apart
    · omega
    · refine (Nat.not_lt.mp fun later => ?_).trans low
      exact Bool.false_ne_true ((cursor.free inside).symm.trans (passed _ (Nat.le_refl _) later))
  intro s low high
  cases (TcpEffect.next_mss_effect iR iM eR eM row mss).mp size with
  | whole _ hole no_run =>
    by_cases past : row.incarnation.send.max.val ≤ s
    · exact board.unsacked_at_max past
    · exact ahead hole s low ((Nat.not_le.mp past).trans_le (Nat.not_lt.mp no_run))
  | cut _ hole _ room =>
    have := TcpEffect.sub0_val room
    rw [TcpEffect.lesser_val] at high
    exact ahead hole s low (by omega)

/-- No octet of a planned segment's text is held on the scoreboard. -/
theorem plan_unsacked (board : SackBoardInv lw row) (cursor : SendCursor lw row)
    (planned : output.Conn.plan iR iM eR eM row = ok (.Segment pl))
    (unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (first : row.incarnation.resend = .First → row.incarnation.send.una.val < row.incarnation.send.max.val →
      row.incarnation.send_cold.rxt.val ≤ row.incarnation.send.una.val)
    (hot : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 → row.sacked.len.val = 0) :
    Unsacked lw row.sacked pl.seq.val (pl.seq.val + pl.text.val) := by
  cases plan_text_source planned with
  | empty none => intro s low high; omega
  | lost planned => exact lost_unsacked board planned
  | first owed planned => exact first_unsacked board planned unaMax (first owed)
  | retry planned =>
    rcases Nat.eq_zero_or_pos pl.text.val with none | text
    · intro s low high; omega
    · exact retry_unsacked board planned text
  | limited atMax => exact fun s low _ => board.unsacked_at_max (atMax ▸ low)
  | hot clear => exact fun s _ _ => sacked_empty (hot clear) s
  | new atNext size le =>
    rw [atNext]
    exact fun s low high => next_unsacked board cursor size s low (by omega)

end TcpLayerSackInv
