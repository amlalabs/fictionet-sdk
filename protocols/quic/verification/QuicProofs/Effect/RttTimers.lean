module

public import QuicProofs.Effect.RttProofs
import all FictionetProtoQuic.Groups.rtt_ArmOutcome
import all FictionetProtoQuic.Groups.rtt_Quic_arm
import all FictionetProtoQuic.Groups.rtt_Quic_base_pto
import all FictionetProtoQuic.Groups.rtt_Quic_pto
import all FictionetProtoQuic.Groups.rtt_decode_ack_delay
import all FictionetProtoQuic.Groups.rtt_is_application

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_core QuicRttProofs

namespace QuicRttTimers

def outcome : fictionet_proto_quic.rtt.ArmOutcome → RttSpec.Quic.ArmOutcome
  | .Deadline numberSpace time => .deadline (space numberSpace) time.val
  | .Lifetime time => .lifetime time.val

private theorem factor_spec (count : U8) (small : count.val < 128) :
    (1#u128 <<< count) ⦃ result => result.val = 2^count.val ⦄ := by
  obtain ⟨result, hr, hv, _⟩ := TableProofs.ok_of_spec
    (U128.ShiftLeft_spec 1#u128 count (by scalar_tac))
  rw [hr]
  simp only [spec_ok]
  rw [hv]
  simp only [show (1#u128).val = 1 from rfl, Nat.shiftLeft_eq,
    Nat.one_mul, show U128.size = 2^128 from by simp [U128.size, U128.numBits]]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)

attribute [local step] factor_spec

theorem base_spec (before : fictionet_proto_quic.rtt.Quic) (cfg : fictionet_proto_quic.rtt.Config)
    (numberSpace : fictionet_proto_quic.rtt.Space) (confirmed : Bool) (cap : U64) :
    fictionet_proto_quic.rtt.Quic.base_pto before cfg numberSpace confirmed cap ⦃ result =>
      result.val = QuicRttFacts.base (config cfg) (state before) (space numberSpace) confirmed cap.val ⦄ := by
  cases numberSpace <;> unfold fictionet_proto_quic.rtt.Quic.base_pto <;> simp only [RttProofs.from_u64] <;>
    step* by scalar_tac
  all_goals simp_all [QuicRttFacts.base, config, state, space]

theorem pto_spec (before : fictionet_proto_quic.rtt.Quic) (cfg : fictionet_proto_quic.rtt.Config)
    (numberSpace : fictionet_proto_quic.rtt.Space) (confirmed : Bool) (cap idle start : U64)
    (valid : (config cfg).Valid) :
    fictionet_proto_quic.rtt.Quic.pto before cfg numberSpace confirmed cap idle start ⦃ result =>
      RttProofs.outcome result = RttSpec.Quic.ptoWithin (config cfg) (state before)
        (space numberSpace) confirmed cap.val idle.val start.val ⦄ := by
  let expected := QuicRttFacts.base (config cfg) (state before) (space numberSpace) confirmed cap.val
  have positive : expected ≠ 0 := by
    have floor := Nat.le_max_right (4 * (state before).variation) (config cfg).granularity
    simp only [RttSpec.Quic.Config.Valid] at valid
    simp only [expected, QuicRttFacts.base]
    omega
  obtain ⟨duration, hd, hdv⟩ := TableProofs.ok_of_spec (base_spec before cfg numberSpace confirmed cap)
  change duration.val = expected at hdv
  have idleFits : idle.val < 2^64 := by scalar_tac
  have criterion := QuicRttFacts.fits_deadline expected before.count.val idle.val start.val idleFits
  rw [QuicRttFacts.pto_form]
  change fictionet_proto_quic.rtt.Quic.pto before cfg numberSpace confirmed cap idle start ⦃ result =>
    RttProofs.outcome result = if start.val + expected * 2^before.count.val < idle.val then
      .deadline (start.val + expected * 2^before.count.val) else .lifetime idle.val ⦄
  unfold fictionet_proto_quic.rtt.Quic.pto
  simp only [RttProofs.from_u64]
  split
  · have late : ¬start.val + expected * 2^before.count.val < idle.val := by scalar_tac
    simp only [spec_ok, RttProofs.outcome, ite_eq_right late]
  · have startFits : start.val < idle.val := by scalar_tac
    rw [hd]
    simp only [bind_ok]
    split
    · have late : ¬start.val + expected * 2^before.count.val < idle.val := by
        intro h
        rcases (criterion.mp h).2 with zero | ⟨count, _⟩
        · exact positive zero
        · scalar_tac
      simp only [spec_ok, RttProofs.outcome, ite_eq_right late]
    · have countFits : before.count.val < 64 := by scalar_tac
      obtain ⟨factor, hf, hfv⟩ := TableProofs.ok_of_spec
        (factor_spec before.count (by omega))
      have factorPositive : 0 < factor.val := by rw [hfv]; exact Nat.two_pow_pos _
      obtain ⟨elapsed, he, hev, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := idle) (y := start) (by scalar_tac))
      obtain ⟨room, hr, hrv, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := elapsed) (y := 1#u64) (by scalar_tac))
      obtain ⟨quotient, hq, hqv⟩ := TableProofs.ok_of_spec
        (U128.div_spec (UScalar.cast .U128 room) (y := factor) (by scalar_tac))
      simp only [hf, he, hr, hq, lift, bind_ok]
      split
      · have late : ¬start.val + expected * 2^before.count.val < idle.val := by
          intro h
          have fits : expected ≤ (idle.val - start.val - 1) / 2^before.count.val := by
            rcases (criterion.mp h).2 with zero | ⟨_, fits⟩
            · exact False.elim (positive zero)
            · exact fits
          scalar_tac
        simp only [spec_ok, RttProofs.outcome, ite_eq_right late]
      · have fits : duration.val ≤ room.val / factor.val := by scalar_tac
        have productFits : duration.val * factor.val ≤ room.val :=
          (Nat.le_div_iff_mul_le factorPositive).mp fits
        have onTime : start.val + expected * 2^before.count.val < idle.val := by
          rw [← hdv, ← hfv]
          scalar_tac
        step* by scalar_tac
        all_goals simp_all [RttProofs.outcome]
        all_goals scalar_tac

theorem ack_delay_spec (exponent : U8) (field : U64) :
    fictionet_proto_quic.rtt.decode_ack_delay exponent field ⦃ result =>
      result.map (·.val) = RttSpec.decodeAckDelay exponent.val field.val ⦄ := by
  unfold fictionet_proto_quic.rtt.decode_ack_delay
  split
  · have invalid : ¬exponent.val ≤ 20 := by scalar_tac
    have rejected : ¬(exponent.val ≤ 20 ∧ field.val < 2^62) := by omega
    simp only [RttSpec.decodeAckDelay, ite_eq_right rejected, spec_ok, Option.map_none]
  · have exponentFits : exponent.val ≤ 20 := by scalar_tac
    split
    · have invalid : ¬field.val < 2^62 := by scalar_tac
      have rejected : ¬(exponent.val ≤ 20 ∧ field.val < 2^62) := by omega
      simp only [RttSpec.decodeAckDelay, ite_eq_right rejected, spec_ok, Option.map_none]
    · have fieldFits : field.val < 2^62 := by scalar_tac
      have power : 2^exponent.val ≤ 2^20 := Nat.pow_le_pow_right (by decide) exponentFits
      have product : field.val * 2^exponent.val < 2^128 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt fieldFits) power) (by decide)
      step* by scalar_tac
      all_goals simp_all [RttSpec.decodeAckDelay, RttSpec.ackDelayMillis]

theorem is_application_spec (numberSpace : fictionet_proto_quic.rtt.Space) :
    fictionet_proto_quic.rtt.is_application numberSpace = ok (match numberSpace with
      | .Application => true
      | _ => false) := by
  cases numberSpace <;> rfl

theorem arm_row_spec (context : fictionet_proto_quic.rtt.Arm) (acc : Option fictionet_proto_quic.rtt.ArmOutcome)
    (numberSpace : fictionet_proto_quic.rtt.Space) (last : U64) (valid : (config context.cfg).Valid) :
    fictionet_proto_quic.rtt.Arm.Insts.Fictionet_coreTableFoldSpaceU64OptionArmOutcome.row context acc numberSpace last ⦃
      result => result.map outcome = QuicRttFacts.armStep (config context.cfg) (state context.state)
        context.confirmed context.cap.val context.idle.val (acc.map outcome) ⟨space numberSpace, last.val⟩ ⦄ := by
  obtain ⟨timer, ht, htv⟩ := TableProofs.ok_of_spec
    (pto_spec context.state context.cfg numberSpace context.confirmed context.cap context.idle last valid)
  rw [QuicRttFacts.armStep_timer, ← htv]
  clear htv
  cases numberSpace <;> cases hc : context.confirmed <;>
    simp_all [fictionet_proto_quic.rtt.Arm.Insts.Fictionet_coreTableFoldSpaceU64OptionArmOutcome.row,
      is_application_spec, RttSpec.Quic.eligibleTimer, space]
  all_goals cases timer <;> cases acc
  all_goals rename_i selected; cases selected
  all_goals simp_all [spec_ok, outcome, RttProofs.outcome, QuicRttFacts.choose, space]
  all_goals split <;> simp_all [spec_ok, outcome, space]

def candidateRows (rows : List (Option (fictionet_proto_quic.rtt.Space × U64))) : List RttSpec.Quic.TimerCandidate :=
  rows.filterMap fun row => row.map (fun entry => ⟨space entry.1, entry.2.val⟩)

private def rowResult (context : fictionet_proto_quic.rtt.Arm) (acc : Option fictionet_proto_quic.rtt.ArmOutcome)
    (numberSpace : fictionet_proto_quic.rtt.Space) (last : U64) : Option fictionet_proto_quic.rtt.ArmOutcome :=
  (Option.ofResult (fictionet_proto_quic.rtt.Arm.Insts.Fictionet_coreTableFoldSpaceU64OptionArmOutcome.row
    context acc numberSpace last)).getD none

private theorem row_result_spec (context : fictionet_proto_quic.rtt.Arm) (acc : Option fictionet_proto_quic.rtt.ArmOutcome)
    (numberSpace : fictionet_proto_quic.rtt.Space) (last : U64) (valid : (config context.cfg).Valid) :
    fictionet_proto_quic.rtt.Arm.Insts.Fictionet_coreTableFoldSpaceU64OptionArmOutcome.row context acc numberSpace last =
      ok (rowResult context acc numberSpace last) ∧
    (rowResult context acc numberSpace last).map outcome =
      QuicRttFacts.armStep (config context.cfg) (state context.state) context.confirmed
        context.cap.val context.idle.val (acc.map outcome) ⟨space numberSpace, last.val⟩ := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (arm_row_spec context acc numberSpace last valid)
  have same : rowResult context acc numberSpace last = result := by
    unfold rowResult
    rw [hr]
    rfl
  rw [same]
  exact ⟨hr, hv⟩

private theorem arm_fold_rows (context : fictionet_proto_quic.rtt.Arm)
    (rows : List (Option (fictionet_proto_quic.rtt.Space × U64))) (acc : Option fictionet_proto_quic.rtt.ArmOutcome) (valid : (config context.cfg).Valid) :
    (rows.foldl (TableProofs.foldRow (rowResult context)) acc).map outcome =
      (candidateRows rows).foldl
        (QuicRttFacts.armStep (config context.cfg) (state context.state) context.confirmed
          context.cap.val context.idle.val) (acc.map outcome) := by
  induction rows generalizing acc with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | none => simpa [TableProofs.foldRow, candidateRows] using ih acc
    | some entry =>
      have h := ih (rowResult context acc entry.1 entry.2)
      rw [(row_result_spec context acc entry.1 entry.2 valid).2] at h
      simpa [TableProofs.foldRow, candidateRows] using h

theorem arm_spec (before : fictionet_proto_quic.rtt.Quic) (cfg : fictionet_proto_quic.rtt.Config) (confirmed : Bool)
    (cap : U64) (loss : Option U64) (candidates : table.Table fictionet_proto_quic.rtt.Space U64 3#usize) (idle : U64) (valid : (config cfg).Valid) :
    fictionet_proto_quic.rtt.Quic.arm before cfg confirmed cap loss candidates idle ⦃ result =>
      result.map outcome = RttSpec.Quic.armWithin (config cfg) (state before) confirmed cap.val
        (loss.map (·.val)) (candidateRows candidates.rows.val) idle.val ⦄ := by
  let context : fictionet_proto_quic.rtt.Arm := fictionet_proto_quic.rtt.Arm.mk before cfg confirmed cap idle
  have pure : TableProofs.PureFold
      fictionet_proto_quic.rtt.Arm.Insts.Fictionet_coreTableFoldSpaceU64OptionArmOutcome context (rowResult context) := by
    intro acc numberSpace last
    exact (row_result_spec context acc numberSpace last valid).1
  have folded := TableProofs.fold_spec
    fictionet_proto_quic.rtt.Arm.Insts.Fictionet_coreTableFoldSpaceU64OptionArmOutcome
      candidates context (rowResult context) pure none
  rw [QuicRttFacts.arm_form]
  cases loss with
  | some time => simp [fictionet_proto_quic.rtt.Quic.arm, core.option.Option.is_some, spec_ok]
  | none =>
    change table.Table.fold fictionet_proto_quic.rtt.Arm.Insts.Fictionet_coreTableFoldSpaceU64OptionArmOutcome
      candidates context none ⦃ result => result.map outcome =
        (candidateRows candidates.rows.val).foldl
          (QuicRttFacts.armStep (config cfg) (state before) confirmed cap.val idle.val) none ⦄
    rw [folded]
    simp only [spec_ok]
    exact arm_fold_rows context candidates.rows.val none valid

#print axioms ack_delay_spec
#print axioms base_spec
#print axioms pto_spec
#print axioms arm_row_spec
#print axioms arm_spec

end QuicRttTimers
