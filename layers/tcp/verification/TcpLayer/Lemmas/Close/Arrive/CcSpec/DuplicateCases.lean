import TcpLayer.Effect.Arrive.DuplicateSteps
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec

/-! # The two outcomes of `Conn::duplicate`

`duplicate_cc_spec` says when the congestion step of either algorithm asks for a fast
retransmit. `duplicate_cases` splits the whole call by that answer: it starts a fast
retransmit (`Retransmits`), or it keeps the recovery state (`Keeps`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveCcSpec

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The congestion step asks for a fast retransmit exactly at `DupFirstGuard`. It then enters
fast recovery with three duplicate ACKs counted; otherwise it keeps the recovery state. -/
theorem duplicate_cc_spec {row : conn.Conn B E} {flight : U64} {c : congestion.Congestion}
    {cc : conn.Cc} {resend : conn.Resend}
    (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (step : TcpEffect.DuplicateCc row flight c cc resend) :
    c.mss = row.incarnation.congestion.mss ∧
    (resend = .First ↔ DupFirstGuard row.incarnation.congestion row.incarnation.send.una) ∧
    (resend = .First → c.recovery = .Fast ∧ c.duplicate_acks.val = 3) ∧
    (resend ≠ .First → c.recovery = row.incarnation.congestion.recovery) := by
  cases step with
  | reno _ run =>
    obtain ⟨_, _, ran, same, -, -, -, -, first, enter, keep, -⟩ :=
      duplicate_ack_total_spec row.incarnation.congestion flight row.incarnation.send.una
        row.incarnation.send.max mss
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    exact ⟨same, first, fun is => ⟨(enter is).1, (enter is).2.1⟩, fun not => (keep not).2⟩
  | cubic _ run =>
    obtain ⟨_, _, _, ran, same, -, -, -, -, first, enter, keep, -⟩ :=
      cubic_duplicate_ack_total_spec row.incarnation.congestion row.incarnation.cc.cubic flight
        row.incarnation.send.una row.incarnation.send.max mss
    cases ok_inj (ran.symm.trans run)
    exact ⟨same, first, fun is => ⟨(enter is).1, (enter is).2.1⟩, fun not => (keep not).2⟩

/-- `duplicate` started a fast retransmit. -/
structure Retransmits (row out : conn.Conn B E) : Prop where
  guard : DupFirstGuard row.incarnation.congestion row.incarnation.send.una
  resend : out.incarnation.resend = .First
  recovery : out.incarnation.congestion.recovery = .Fast
  ecn : out.incarnation.ecn = TcpEffect.duplicateEcnState row
  sack_dups : out.incarnation.send_cold.sack_dups = 0#u8

/-- `duplicate` started no fast retransmit. -/
structure Keeps (row out : conn.Conn B E) : Prop where
  recovery : out.incarnation.congestion.recovery = row.incarnation.congestion.recovery
  first : out.incarnation.resend = .First ↔ row.incarnation.resend = .First
  resend : row.incarnation.congestion.recovery ≠ .Fast → out.incarnation.resend = row.incarnation.resend
  rxt : out.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt
  ecn : out.incarnation.ecn = row.incarnation.ecn
  sack_dups : out.incarnation.send_cold.sack_dups = row.incarnation.send_cold.sack_dups

/-- `duplicate` starts a fast retransmit when the ACK repeats the last window heard at
`DupFirstGuard`, and keeps the recovery state otherwise. -/
theorem duplicate_cases {row out : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM row window ece newSack = ok out) :
    (row.incarnation.has_rx_ack_window = true ∧ row.incarnation.last_rx_ack_window = window ∧
      Retransmits row out) ∨
    ((row.incarnation.has_rx_ack_window = true → row.incarnation.last_rx_ack_window = window →
        ¬ DupFirstGuard row.incarnation.congestion row.incarnation.send.una) ∧ Keeps row out) := by
  cases TcpEffect.duplicate_to_run iR iM eR eM h with
  | window_update ep changed tail =>
    obtain ⟨_, rfl, -⟩ := ep.writes
    obtain ⟨_, _, _, _, rfl, -, first, resend⟩ := tail.writes
    refine .inr ⟨fun heard same => ?_, rfl, first, fun other => resend.resolve_right other, rfl, rfl, rfl⟩
    rcases changed with unheard | differs
    · exact absurd (heard.symm.trans unheard) (by decide)
    · exact absurd same differs
  | duplicate ep heard same _ _ cc limited resend tail =>
    obtain ⟨sent, rfl, -⟩ := ep.writes
    obtain ⟨-, asks, enter, keep⟩ := duplicate_cc_spec (by exact mss) cc
    obtain ⟨_, _, rfl⟩ := limited.writes
    obtain ⟨_, _, _, _, rfl, -, first, kept⟩ := tail.writes
    have capped (c : congestion.Congestion) :
        (TcpEffect.duplicateCapCongestion
          { row with incarnation.send_cold.ep_seg_sent := sent } ece c).recovery = c.recovery := by
      unfold TcpEffect.duplicateCapCongestion
      split <;> rfl
    obtain ⟨other, rfl⟩ | ⟨is, _, _, _, _, _, _, _, _, rfl⟩ := resend.changes
    · refine .inr ⟨fun _ _ guard => other (asks.mpr guard), (capped _).trans (keep other), first,
        fun slow => kept.resolve_right fun fast => slow ?_, rfl, rfl, rfl⟩
      exact ((capped _).trans (keep other)).symm.trans fast
    · exact .inl ⟨heard, same, asks.mp is, first.mpr rfl, (capped _).trans (enter is).1, rfl, rfl⟩

/-- `duplicate` leaves the end of the hold alone. -/
theorem duplicate_hold_end {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (mss : x.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    d.ecn.hold_end = x.ecn.hold_end := by
  rcases duplicate_cases mss run with ⟨-, -, starts⟩ | ⟨-, keeps⟩
  · have ecn : d.ecn = TcpEffect.duplicateEcnState x := starts.ecn
    rw [ecn]
    unfold TcpEffect.duplicateEcnState
    split <;> rfl
  · have ecn : d.ecn = x.ecn := keeps.ecn
    rw [ecn]

end TcpLayerTopCloseArriveCcSpec
