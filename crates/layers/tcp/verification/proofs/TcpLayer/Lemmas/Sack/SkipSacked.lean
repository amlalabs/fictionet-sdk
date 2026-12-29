import TcpLayer.Effect.Output.SkipSacked
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Scoreboard.FirstHoleTotal

/-! # SND.NXT past the text the peer reported

`skip_sacked` leaves SND.NXT at the first octet from it on that the scoreboard does not hold (RFC 2018 section 5: "the
data sender will skip that segment during any later retransmission"). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery (sacked)

set_option autoImplicit false

namespace TcpLayerSackInv

/-- `next` is the first octet from SND.NXT on, up to SND.MAX, that the scoreboard of `row` does not hold. -/
structure FirstUnsacked {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} (lw : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (next : U64) : Prop where
  from_ : row.incarnation.send.next.val ≤ next.val
  within : next.val ≤ max row.incarnation.send.next.val row.incarnation.send.max.val
  passed : ∀ s, row.incarnation.send.next.val ≤ s → s < next.val →
    sacked (boardOf (lw.view row.sacked.rows) row.sacked.len) s = true
  free : next.val < row.incarnation.send.max.val →
    sacked (boardOf (lw.view row.sacked.rows) row.sacked.len) next.val = false

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {row next : conn.Conn B E}

theorem skip_sacked_rfc (board : SackBoardInv lw row) (run : output.Conn.skip_sacked iR iM eR eM row = ok next) :
    ∃ at_, next = { row with incarnation.send.next := at_ } ∧ FirstUnsacked lw row at_ := by
  obtain ⟨hole⟩ := (TcpEffect.skip_sacked_effect iR iM eR eM row next).mp run
  rw [TcpLayerScoreboard.runs_first_hole_eq _ _ lw] at hole
  refine ⟨_, rfl, ?_⟩
  obtain ⟨past, start, -⟩ | ⟨ahead, from_, passed, ⟨open_, within, free⟩ | ⟨atMax, -⟩⟩ :=
    TcpLayerScoreboard.first_hole_rfc _ _ _ _ _ _ hole board.apart
  · exact ⟨start.ge, by omega, fun s _ _ => by omega, fun _ => by omega⟩
  · exact ⟨from_, by omega, passed, fun _ => free _ (Nat.le_refl _) open_⟩
  · exact ⟨from_, by omega, passed, fun _ => by omega⟩

/-- `skip_sacked` always answers on a well-formed scoreboard. -/
theorem skip_sacked_total (board : SackBoardInv lw row) :
    ∃ at_, output.Conn.skip_sacked iR iM eR eM row = ok { row with incarnation.send.next := at_ } ∧
      FirstUnsacked lw row at_ := by
  obtain ⟨at_, holeEnd, hole, -⟩ := TcpLayerScoreboard.runs_first_hole_total lw row.sacked board.1
    row.incarnation.send.next row.incarnation.send.max
  have run := (TcpEffect.skip_sacked_effect iR iM eR eM row _).mpr (.mk hole)
  obtain ⟨_, same, first⟩ := skip_sacked_rfc board run
  obtain rfl := congrArg (·.incarnation.send.next) same
  exact ⟨_, run, first⟩

/-- The peer never reports the octet at SND.UNA or below: SND.NXT stays there. -/
theorem FirstUnsacked.stays {at_ : U64} (first : FirstUnsacked lw row at_) (board : SackBoardInv lw row)
    (low : row.incarnation.send.next.val ≤ row.incarnation.send.una.val) : at_ = row.incarnation.send.next := by
  refine UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.not_lt.mp fun moved => ?_) first.from_)
  obtain ⟨run, member, inside⟩ := List.any_eq_true.mp (first.passed _ (Nat.le_refl _) moved)
  have above := board.above run member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
  omega

/-- With nothing in flight SND.NXT stays. -/
theorem FirstUnsacked.idle {at_ : U64} (first : FirstUnsacked lw row at_) (board : SackBoardInv lw row)
    (idle : row.incarnation.send.max = row.incarnation.send.una) : at_ = row.incarnation.send.next := by
  by_cases low : row.incarnation.send.next.val ≤ row.incarnation.send.una.val
  · exact first.stays board low
  · have within := first.within
    rw [idle] at within
    exact UScalar.eq_of_val_eq (Nat.le_antisymm (by omega) first.from_)

end TcpLayerSackInv
