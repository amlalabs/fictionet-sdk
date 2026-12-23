import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.EndLimitedCredit
import TcpLayer.Effect.Arrive.DuplicateSteps
import TcpLayer.Lemmas.Close.Arrive.CcSpec.DuplicateCases

/-! # TcpLayerTopDataGeneralGoReactCong: the duplicate ACK's frame with the window changed or the same, and the fast round -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section DuplicateQuiet
open TcpLayerArrive (bind_ok_inv ok_inj)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `sack_recovery` changes only cwnd in the congestion state, and only lowers it. -/
theorem sack_recovery_congestion {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.congestion = { x.congestion with cwnd := d.congestion.cwnd } ∧
      d.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧ d.cc = x.cc ∧ RowFrame x d ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  obtain ⟨hw, heq⟩ := TcpLayerNewReno.sack_window_rfc _ _ _ _ hcg
  have hd : d.congestion = cg ∧ d.cc = x.cc ∧ RowFrame x d ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [hd.1]
  exact ⟨heq, by rw [hw]; exact Nat.min_le_left _ _, hd.2.1, hd.2.2⟩

/-- The round check at the start of `duplicate` writes the round's segment count only: nothing
outside fast recovery, and in it a round ends only on time. -/
private theorem ep_check_round {c rounded : conn.Conn B E}
    (step : TcpEffect.DuplicateEpCheck iR iM eR eM c rounded) :
    ∃ count, rounded = { c with incarnation.send_cold.ep_seg_sent := count } ∧
      (c.incarnation.congestion.recovery ≠ .Fast → count = c.incarnation.send_cold.ep_seg_sent) ∧
      RoundRepair c rounded := by
  cases step with
  | not_fast => exact ⟨_, rfl, fun _ => rfl, .inl rfl⟩
  | fast fast checked =>
    obtain ⟨count, same⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM c rounded false checked
    exact ⟨count, same, fun slow => absurd fast slow, ep_round_check_false_repair checked⟩

/-- A changed ACK window bypasses duplicate counting. During fast recovery it
still refreshes the recovery round and can reduce the SACK send window; cwnd falls only there,
in SACK loss recovery (`arrive.rs`: only `Fast` with `Repair::Sack` calls `sack_recovery`). -/
theorem duplicate_window_changed_frame {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool}
    (moved : c.incarnation.has_rx_ack_window = false ∨
      c.incarnation.last_rx_ack_window ≠ window)
    (run : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    (c.incarnation.congestion.recovery ≠ .Fast → d = c) ∧
    d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
    (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      (d.congestion.cwnd.val < c.congestion.cwnd.val → c.congestion.repair = .Sack)) ∧
    d.cc = c.cc ∧ RowFrame c d ∧
    RoundRepair c d := by
  cases TcpEffect.duplicate_to_run iR iM eR eM run with
  | duplicate ep heard same =>
    obtain ⟨_, rfl, -⟩ := ep.writes
    rcases moved with unheard | differs
    · exact absurd (heard.symm.trans unheard) (by decide)
    · exact absurd same differs
  | window_update ep _ tail =>
    obtain ⟨count, rfl, kept, round⟩ := ep_check_round ep
    cases tail with
    | keep =>
      refine ⟨fun slow => ?_, rfl, ⟨le_rfl, fun less => absurd less (Nat.lt_irrefl _)⟩, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, round⟩
      rw [kept slow]
    | sack fast repair ran =>
      obtain ⟨congestion, lower, cc, frame, sent⟩ := sack_recovery_congestion ran
      refine ⟨fun slow => absurd fast slow, congestion, ⟨lower, fun _ => repair⟩, cc,
        RowFrame.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ frame, ?_⟩
      show d.send_cold.ep_seg_sent = _ ∨ (d.send_cold.ep_seg_sent = 0#u64 ∧ _)
      rw [sent]
      exact round

private theorem dupQuiet_ece {c0 c' : congestion.Congestion} {i i1 : U64}
    (hq : DupQuiet c0 c') (hi : seq.min64 c'.cwnd c0.cwnd = ok i)
    (hi1 : seq.min64 c'.ssthresh c0.ssthresh = ok i1) :
    DupQuiet c0 { c' with cwnd := i, ssthresh := i1 } := by
  obtain ⟨heq, hdup, hle, hnf, hcap⟩ := hq
  have hiv := TcpEffect.min64_val hi
  have hi1v := TcpEffect.min64_val hi1
  have hss : c'.ssthresh = c0.ssthresh := by rw [heq]
  have hi1e : i1 = c0.ssthresh := UScalar.eq_of_val_eq (by rw [hi1v, hss]; exact Nat.min_self _)
  subst hi1e
  refine ⟨?_, hdup, ?_, fun hn => ?_, ?_⟩
  · rw [heq]
  · show i.val ≤ _; omega
  · apply UScalar.eq_of_val_eq
    show i.val = _
    rw [hiv, hnf hn]; exact Nat.min_self _
  · show i.val ≤ _; omega

private theorem dupQuiet_sack {c0 c' c'' : congestion.Congestion}
    (hq : DupQuiet c0 c') (heq : c'' = { c' with cwnd := c''.cwnd })
    (hle : c''.cwnd.val ≤ c'.cwnd.val) (hfast : c0.recovery = .Fast) :
    DupQuiet c0 c'' := by
  obtain ⟨heq', hdup, hle', -, hcap⟩ := hq
  refine ⟨?_, by rw [heq]; exact hdup, by omega, fun hn => absurd hfast hn, by omega⟩
  rw [heq]; conv_lhs => rw [heq']

/-- A duplicate ACK with an unchanged window keeps the quiet congestion
bounds when it does not request the first fast retransmission; cwnd falls below the old cwnd
capped at LARGEST_WINDOW only in SACK fast recovery (`sack_recovery`). -/
theorem duplicate_quiet_same_window {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool} (hmss : c.congestion.mss.val ≤ 65535)
    (heard : c.has_rx_ack_window = true) (lastWindow : c.last_rx_ack_window = window)
    (hguard : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    DupQuiet c.congestion d.congestion ∧ d.cc = c.cc ∧ RowFrame c d ∧
    (c.congestion.recovery ≠ .Fast → d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent) ∧
    (d.congestion.cwnd.val < min c.congestion.cwnd.val 1073725440 →
      c.congestion.recovery = .Fast ∧ c.congestion.repair = .Sack) ∧
    RoundRepair c d := by
  cases TcpEffect.duplicate_to_run iR iM eR eM h with
  | window_update ep changed =>
    obtain ⟨_, rfl, -⟩ := ep.writes
    rcases changed with unheard | differs
    · exact absurd (heard.symm.trans unheard) (by decide)
    · exact absurd lastWindow differs
  | @duplicate _ _ cA controller _ _ _ _ _ ep _ _ _ _ cc limited resend tail =>
    obtain ⟨count, rfl, kept, round⟩ := ep_check_round ep
    have hnf := fun is => hguard
      ((TcpLayerTopCloseArriveCcSpec.duplicate_cc_spec (by exact hmss) cc).2.1.mp is)
    have step : DupQuiet c.congestion cA ∧ min c.congestion.cwnd.val 1073725440 ≤ cA.cwnd.val := by
      cases cc with
      | reno _ ran => exact duplicate_ack_quiet ran hnf
      | cubic _ ran =>
        obtain ⟨quiet, -, floor⟩ := cubic_duplicate_ack_quiet ran hnf
        exact ⟨quiet, floor⟩
    obtain ⟨_, _, rfl⟩ := limited.writes
    obtain ⟨-, rfl⟩ | ⟨is, _⟩ := resend.changes
    swap
    · exact absurd is hnf
    have ccKept : controller = c.cc := by
      cases cc with
      | reno => rfl
      | cubic _ ran =>
        obtain ⟨-, same, -⟩ := cubic_duplicate_ack_quiet ran hnf
        rw [same]
        exact congrArg conn.Cc.mk (TcpEffect.Congestion.cutOnce_self _ _ _)
    -- the ECN-Echo minimum
    have capped : DupQuiet c.congestion (TcpEffect.duplicateCapCongestion
          { c with incarnation.send_cold.ep_seg_sent := count } ece cA) ∧
        min c.congestion.cwnd.val 1073725440 ≤ (TcpEffect.duplicateCapCongestion
          { c with incarnation.send_cold.ep_seg_sent := count } ece cA).cwnd.val := by
      unfold TcpEffect.duplicateCapCongestion
      split
      · refine ⟨dupQuiet_ece step.1 (TcpEffect.min64_eq _ _) (TcpEffect.min64_eq _ _), ?_⟩
        change _ ≤ (TcpEffect.lesser _ _).val
        rw [TcpEffect.lesser_val]
        exact Nat.le_min.mpr ⟨step.2, Nat.min_le_left _ _⟩
      · exact step
    generalize TcpEffect.duplicateCapCongestion
      { c with incarnation.send_cold.ep_seg_sent := count } ece cA = cE at capped tail
    obtain ⟨quiet, floor⟩ := capped
    cases tail with
    | keep =>
      exact ⟨quiet, ccKept, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, kept,
        fun less => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le less floor)).elim, round⟩
    | sack fast repair ran =>
      obtain ⟨moved, lower, cc, frame, sent⟩ := sack_recovery_congestion ran
      have wasFast : c.congestion.recovery = .Fast :=
        (congrArg congestion.Congestion.recovery quiet.1).symm.trans fast
      have wasSack : c.congestion.repair = .Sack :=
        (congrArg congestion.Congestion.repair quiet.1).symm.trans repair
      refine ⟨dupQuiet_sack quiet moved lower wasFast, cc.trans ccKept,
        RowFrame.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ frame,
        fun slow => absurd wasFast slow, fun _ => ⟨wasFast, wasSack⟩, ?_⟩
      show d.send_cold.ep_seg_sent = _ ∨ (d.send_cold.ep_seg_sent = 0#u64 ∧ _)
      rw [sent]
      exact round

/-- `duplicate` on a row whose congestion state does not pass `DupFirstGuard`
at SND.UNA: an ACK with a window other than the last one heard changes only
cwnd, never raising it, and changes nothing outside fast recovery; otherwise
the congestion state takes a quiet duplicate step and the CUBIC state is
kept. -/
theorem duplicate_quiet {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    ((c.has_rx_ack_window = false ∨ c.last_rx_ack_window ≠ window) →
      (c.congestion.recovery ≠ .Fast → d = c) ∧
      d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
      (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
        (d.congestion.cwnd.val < c.congestion.cwnd.val → c.congestion.repair = .Sack)) ∧
      d.cc = c.cc ∧ RowFrame c d) ∧
    (c.has_rx_ack_window = true → c.last_rx_ack_window = window →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una →
      DupQuiet c.congestion d.congestion ∧ d.cc = c.cc ∧ RowFrame c d) :=
  ⟨fun moved =>
    let f := duplicate_window_changed_frame moved h
    ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1⟩,
    fun heard lastWindow guard => by
      obtain ⟨quiet, cc, frame, _⟩ := duplicate_quiet_same_window hmss heard lastWindow guard h
      exact ⟨quiet, cc, frame⟩⟩

/-- `duplicate` in fast recovery keeps fast recovery, and ends the round only on time
(`RoundRepair`). -/
theorem duplicate_fast_round {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535) (hf : c.congestion.recovery = .Fast)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    d.congestion.recovery = .Fast ∧ RoundRepair c d := by
  by_cases hw : c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window
  · have hg : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una :=
      fun g => g.1 hf
    obtain ⟨hq, -, -, -, -, rep⟩ := duplicate_quiet_same_window hmss hw.1 hw.2 hg h
    exact ⟨(congrArg congestion.Congestion.recovery hq.1).trans hf, rep⟩
  · have moved : c.incarnation.has_rx_ack_window = false ∨
        c.incarnation.last_rx_ack_window ≠ window := by
      cases hh : c.incarnation.has_rx_ack_window
      · exact Or.inl rfl
      · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
    have fr := duplicate_window_changed_frame moved h
    exact ⟨(congrArg congestion.Congestion.recovery fr.2.1).trans hf, fr.2.2.2.2.2⟩

/-- The duplicate stage of the ACK check (`duplicate` or nothing) in fast recovery. -/
theorem dup_stage_fast {x d : conn.Conn B E} {cond : Bool} {window : U16} {ece newSack : Bool}
    (hmss : x.congestion.mss.val ≤ 65535) (hf : x.congestion.recovery = .Fast)
    (h : (if cond = true then arrive.Conn.duplicate iR iM eR eM x window ece newSack
      else ok x) = ok d) :
    d.congestion.recovery = .Fast ∧ RoundRepair x d := by
  split at h
  · exact duplicate_fast_round hmss hf h
  · obtain rfl := ok_inj h
    exact ⟨hf, Or.inl rfl⟩

end DuplicateQuiet

#print axioms duplicate_quiet

end TcpLayerTopDataGeneralGoReactCong
