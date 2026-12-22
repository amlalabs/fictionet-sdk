module

public import FictionetProtoQuic
public import RttProofs
public import QuicProofs.Lemmas.RttFacts
import all FictionetProtoQuic.Groups.rtt_Config
import all FictionetProtoQuic.Groups.rtt_Config_Insts_CoreDefaultDefault_default
import all FictionetProtoQuic.Groups.rtt_Quic_average
import all FictionetProtoQuic.Groups.rtt_Quic_discard_keys
import all FictionetProtoQuic.Groups.rtt_Quic_expire
import all FictionetProtoQuic.Groups.rtt_Quic_latest_rtt
import all FictionetProtoQuic.Groups.rtt_Quic_minimum_rtt
import all FictionetProtoQuic.Groups.rtt_Quic_new
import all FictionetProtoQuic.Groups.rtt_Quic_refresh_minimum
import all FictionetProtoQuic.Groups.rtt_Quic_rtt_variation
import all FictionetProtoQuic.Groups.rtt_Quic_smoothed_rtt
import all FictionetProtoQuic.Groups.rtt_Quic_update
import all FictionetProtoQuic.Groups.rtt_Space
import all FictionetProtoQuic.Groups.rtt_adjusted_value
import all FictionetProtoQuic.Groups.rtt_used_delay

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_core

namespace QuicRttProofs

def space : fictionet_proto_quic.rtt.Space → RttSpec.Quic.Space
  | .Initial => .initial
  | .Handshake => .handshake
  | .Application => .application

def choice (policies : fictionet_proto_quic.rtt.Choice) : RttSpec.Quic.Choice :=
  ⟨policies.ignore_initial_delay, policies.skip_undercut⟩

def config (cfg : fictionet_proto_quic.rtt.Config) : RttSpec.Quic.Config :=
  ⟨cfg.initial_rtt.val, cfg.granularity.val⟩

def state (before : fictionet_proto_quic.rtt.Quic) : RttSpec.Quic.State :=
  { sampled := before.sampled
    latest := before.latest.val
    minimum := before.minimum.val
    smoothed := before.smoothed.val
    variation := before.variation.val
    count := before.count.val }

def packet (number : U64) (record : fictionet_proto_quic.rtt.Packet) : RttSpec.Quic.Packet :=
  ⟨number.val, record.path.val, record.sent_at.val, record.eliciting⟩

theorem space_clone_spec (before : fictionet_proto_quic.rtt.Space) :
    fictionet_proto_quic.rtt.Space.Insts.CoreCloneClone.clone before ⦃ result => result = before ⦄ := by
  cases before <;> simp [fictionet_proto_quic.rtt.Space.Insts.CoreCloneClone.clone, spec_ok]

theorem config_new_spec (initial granularity : U64) :
    fictionet_proto_quic.rtt.Config.new initial granularity ⦃ result =>
      result.map config = if granularity.val = 0 then none else some ⟨initial.val, granularity.val⟩ ⦄ := by
  unfold fictionet_proto_quic.rtt.Config.new
  split
  · have zero : granularity.val = 0 := by scalar_tac
    simp [spec_ok, zero]
  · have positive : granularity.val ≠ 0 := by scalar_tac
    simp [spec_ok, positive, config]

theorem config_default_spec :
    fictionet_proto_quic.rtt.Config.Insts.CoreDefaultDefault.default ⦃ result => config result = {} ⦄ := by
  simp [fictionet_proto_quic.rtt.Config.Insts.CoreDefaultDefault.default, spec_ok, config]

theorem used_delay_spec (policies : fictionet_proto_quic.rtt.Choice) (numberSpace : fictionet_proto_quic.rtt.Space)
    (confirmed : Bool) (delay : U128) (cap : U64) :
    fictionet_proto_quic.rtt.used_delay policies numberSpace confirmed delay cap ⦃ result =>
      result.val = RttSpec.Quic.usedDelay (choice policies) (space numberSpace)
        confirmed delay.val cap.val ⦄ := by
  unfold fictionet_proto_quic.rtt.used_delay
  simp only [RttProofs.from_u64]
  cases numberSpace <;> step* by scalar_tac
  all_goals simp_all [choice, space, RttSpec.Quic.usedDelay]

attribute [local step] used_delay_spec

theorem adjusted_value_spec (value gap : U64) (delay : U128) (withinSample : gap.val ≤ value.val) :
    fictionet_proto_quic.rtt.adjusted_value value gap delay ⦃ result =>
      result.val = if delay.val ≤ gap.val then value.val - delay.val else value.val ⦄ := by
  unfold fictionet_proto_quic.rtt.adjusted_value
  step*

theorem average_spec (before : fictionet_proto_quic.rtt.Quic) (value : U64) :
    fictionet_proto_quic.rtt.Quic.average before value ⦃ result =>
      state result = { state before with
        smoothed := (7 * before.smoothed.val + value.val) / 8
        variation := (3 * before.variation.val + RttSpec.distance before.smoothed.val value.val) / 4 } ⦄ := by
  unfold fictionet_proto_quic.rtt.Quic.average
  split <;> step* by scalar_tac
  all_goals simp_all [state, RttSpec.distance]
  all_goals scalar_tac

attribute [local step] adjusted_value_spec average_spec

theorem update_spec (before : fictionet_proto_quic.rtt.Quic) (policies : fictionet_proto_quic.rtt.Choice)
    (numberSpace : fictionet_proto_quic.rtt.Space) (confirmed : Bool) (sampleValue : U64) (delay : U128) (cap : U64) :
    fictionet_proto_quic.rtt.Quic.update before policies numberSpace confirmed sampleValue delay cap ⦃ result =>
      state result = RttSpec.Quic.update (state before) (choice policies)
        (space numberSpace) confirmed sampleValue.val delay.val cap.val ⦄ := by
  have minimumMod : min before.minimum.val sampleValue.val % 18446744073709551616 =
      min before.minimum.val sampleValue.val := Nat.mod_eq_of_lt (by scalar_tac)
  unfold fictionet_proto_quic.rtt.Quic.update
  simp only [RttProofs.from_u64]
  step* by scalar_tac
  all_goals simp_all [state, choice, RttSpec.Quic.update, RttSpec.distance,
    QuicRttFacts.adjusted_eq, QuicRttFacts.undercut_eq, RttSpec.Quic.usedDelay]
  all_goals repeat' (split <;> simp_all)
  all_goals cases confirmed <;> simp_all

theorem initial_spec (cfg : fictionet_proto_quic.rtt.Config) :
    fictionet_proto_quic.rtt.Quic.new cfg ⦃ result => state result = RttSpec.Quic.initial (config cfg) ⦄ := by
  unfold fictionet_proto_quic.rtt.Quic.new
  step* by scalar_tac
  all_goals simp_all [state, config, RttSpec.Quic.initial, RttSpec.ceilDiv, RttProofs.ceilDiv_eq]
  all_goals scalar_tac

theorem refresh_spec (before : fictionet_proto_quic.rtt.Quic) (newest : U64) :
    fictionet_proto_quic.rtt.Quic.refresh_minimum before newest ⦃ result =>
      state result = RttSpec.Quic.refreshMinimum (state before) newest.val ⦄ := by
  simp [fictionet_proto_quic.rtt.Quic.refresh_minimum, spec_ok, state, RttSpec.Quic.refreshMinimum]

theorem expire_spec (before : fictionet_proto_quic.rtt.Quic) (bounded : (state before).Bounded) :
    fictionet_proto_quic.rtt.Quic.expire before ⦃ result =>
      state result = RttSpec.Quic.expireWithin (state before) ⦄ := by
  have count : before.count.val ≤ 64 := by
    simp only [RttSpec.Quic.State.Bounded, state] at bounded
    omega
  unfold fictionet_proto_quic.rtt.Quic.expire
  split <;> step* by scalar_tac
  all_goals simp_all [state, RttSpec.Quic.expireWithin]
  all_goals omega

theorem discard_spec (before : fictionet_proto_quic.rtt.Quic) :
    fictionet_proto_quic.rtt.Quic.discard_keys before ⦃ result =>
      state result = RttSpec.Quic.discardKeys (state before) ⦄ := by
  simp [fictionet_proto_quic.rtt.Quic.discard_keys, spec_ok, state, RttSpec.Quic.discardKeys]

theorem latest_spec (before : fictionet_proto_quic.rtt.Quic) :
    fictionet_proto_quic.rtt.Quic.latest_rtt before ⦃ result =>
      result.map (·.val) = if before.sampled then some before.latest.val else none ⦄ := by
  unfold fictionet_proto_quic.rtt.Quic.latest_rtt
  split <;> simp only [spec_ok, Option.map_some, Option.map_none]

theorem minimum_spec (before : fictionet_proto_quic.rtt.Quic) :
    fictionet_proto_quic.rtt.Quic.minimum_rtt before ⦃ result =>
      result.map (·.val) = if before.sampled then some before.minimum.val else none ⦄ := by
  unfold fictionet_proto_quic.rtt.Quic.minimum_rtt
  split <;> simp only [spec_ok, Option.map_some, Option.map_none]

theorem smoothed_spec (before : fictionet_proto_quic.rtt.Quic) :
    fictionet_proto_quic.rtt.Quic.smoothed_rtt before ⦃ result => result.val = (state before).smoothed ⦄ := by
  simp [fictionet_proto_quic.rtt.Quic.smoothed_rtt, spec_ok, state]

theorem variation_spec (before : fictionet_proto_quic.rtt.Quic) :
    fictionet_proto_quic.rtt.Quic.rtt_variation before ⦃ result => result.val = (state before).variation ⦄ := by
  simp [fictionet_proto_quic.rtt.Quic.rtt_variation, spec_ok, state]

#print axioms update_spec
#print axioms initial_spec
#print axioms expire_spec
#print axioms discard_spec

end QuicRttProofs
