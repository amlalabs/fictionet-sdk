module

public import FictionetCore
public import Table
public import RttSpec
public import RttFacts

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_core

namespace RttProofs

def interval (bounds : rtt.Interval) : RttSpec.Precision.Interval :=
  ⟨bounds.lower.val, bounds.upper.val⟩

def estimate (bounds : rtt.Estimate) : RttSpec.Precision.Estimate :=
  ⟨interval bounds.smoothed, interval bounds.variation⟩

def config (cfg : rtt.TcpConfig) : RttSpec.Tcp.Config :=
  ⟨cfg.granularity.val, cfg.initial_rto.val, cfg.minimum.val, cfg.maximum.map (·.val)⟩

def sample (observation : rtt.TcpSample) : RttSpec.Tcp.Sample :=
  ⟨observation.sent_at.val, observation.acknowledged_at.val,
    observation.retransmitted, observation.timestamp_disambiguated⟩

def tcp (before : rtt.Tcp) : RttSpec.FiniteTcp.State :=
  ⟨before.estimate.map estimate, before.rto.val, before.backoffs.val, before.short_syn_timeout⟩

def outcome : rtt.TimerOutcome → RttSpec.TimerOutcome
  | .Deadline time => .deadline time.val
  | .Lifetime time => .lifetime time.val

def event : rtt.TcpTimerEvent → RttSpec.Tcp.TimerEvent
  | .DataSent => .dataSent
  | .Acknowledgment newData outstanding => .acknowledgment newData outstanding
  | .RestartedAfterExpiry => .restartedAfterExpiry

theorem minimum_spec (a b : U128) :
    rtt.minimum a b ⦃ result => result.val = min a.val b.val ⦄ := by
  unfold rtt.minimum
  split <;> simp only [spec_ok] <;> scalar_tac

theorem maximum_spec (a b : U128) :
    rtt.maximum a b ⦃ result => result.val = max a.val b.val ⦄ := by
  unfold rtt.maximum
  split <;> simp only [spec_ok] <;> scalar_tac

theorem subtract_spec (a b : U128) :
    rtt.subtract a b ⦃ result => result.val = a.val - b.val ⦄ := by
  unfold rtt.subtract
  split
  · simp only [spec_ok]; scalar_tac
  · obtain ⟨result, hr, hv, _⟩ := TableProofs.ok_of_spec
      (U128.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hr]
    simpa only [spec_ok] using hv

theorem first_spec (value : U64) :
    rtt.first value ⦃ result => estimate result = RttSpec.Precision.first value.val ⦄ := by
  obtain ⟨scaled, hs, hsv⟩ := TableProofs.ok_of_spec
    (U128.mul_spec (x := UScalar.cast .U128 value) (y := rtt.SCALE) (by
      simp only [rtt.SCALE]; scalar_tac))
  obtain ⟨half, hh, hhv⟩ := TableProofs.ok_of_spec (U128.div_spec scaled (y := 2#u128) (by decide))
  simp only [rtt.first, lift, bind_ok, hs, hh, spec_ok]
  have scaled_value : scaled.val = value.val * 65536 := by simpa [rtt.SCALE] using hsv
  have half_value : half.val = scaled.val / 2 := by simpa using hhv
  have rounding : value.val * 65536 / 2 = (value.val * 65536 + 2 - 1) / 2 := by omega
  simp only [estimate, interval, RttSpec.Precision.first, RttSpec.Precision.scale,
    RttSpec.ceilDiv, half_value, scaled_value, rounding]

theorem eligible_spec (observation : rtt.TcpSample) :
    rtt.eligible observation ⦃ result => result = decide (sample observation).Eligible ⦄ := by
  unfold rtt.eligible
  split
  · have chronology : ¬ observation.sent_at.val ≤ observation.acknowledged_at.val := by scalar_tac
    simp [sample, RttSpec.Tcp.Sample.Eligible, chronology]
  · have chronology : observation.sent_at.val ≤ observation.acknowledged_at.val := by scalar_tac
    cases hr : observation.retransmitted <;> cases ht : observation.timestamp_disambiguated <;>
      simp [sample, RttSpec.Tcp.Sample.Eligible, chronology, hr, ht]

attribute [step] minimum_spec maximum_spec
attribute [local step] subtract_spec first_spec eligible_spec

theorem next_spec (before : rtt.Estimate) (value : U64)
    (bounded : (estimate before).Bounded) :
    rtt.next before value ⦃ result =>
      estimate result = RttSpec.Precision.next (estimate before) value.val ⦄ := by
  simp only [RttSpec.Precision.Estimate.Bounded, estimate, interval,
    RttSpec.Precision.endpointLimit, RttSpec.Precision.scale] at bounded
  unfold rtt.next
  simp only [rtt.SCALE]
  step* by scalar_tac
  all_goals simp_all [estimate, interval, RttSpec.Precision.next,
    RttSpec.Precision.average, RttSpec.Precision.point, RttSpec.Precision.deviation,
    RttSpec.Precision.scale, RttSpec.ceilDiv]

theorem limit_duration_spec (cfg : rtt.TcpConfig) (duration : U128) :
    rtt.limit_duration cfg duration ⦃ result =>
      result.val = min RttSpec.clockLimit (match cfg.maximum with
        | none => max cfg.minimum.val duration.val
        | some cap => min cap.val (max cfg.minimum.val duration.val)) ⦄ := by
  unfold rtt.limit_duration
  simp only [rtt.HORIZON]
  cases cfg.maximum <;> step* by scalar_tac
  all_goals simp_all [RttSpec.clockLimit]

attribute [local step] next_spec limit_duration_spec

theorem timeout_spec (cfg : rtt.TcpConfig) (bounds : rtt.Estimate)
    (valid : (config cfg).Valid) (bounded : (estimate bounds).Bounded) :
    rtt.timeout cfg bounds ⦃ result => result.val =
      min RttSpec.clockLimit (RttSpec.Precision.timeout ⟨config cfg, valid⟩ (estimate bounds)) ⦄ := by
  simp only [RttSpec.Precision.Estimate.Bounded, estimate, interval,
    RttSpec.Precision.endpointLimit, RttSpec.Precision.scale] at bounded
  unfold rtt.timeout
  simp only [rtt.SCALE]
  step* by scalar_tac
  all_goals cases h : cfg.maximum <;>
    simp_all [RttSpec.Precision.timeout, config, estimate, interval,
      RttSpec.Precision.scale, RttSpec.ceilDiv]

theorem config_new_spec (granularity initial floor : U64) (ceiling : Option U64) :
    rtt.TcpConfig.new granularity initial floor ceiling ⦃ result =>
      result.map config = (RttSpec.Tcp.Config.check
        ⟨granularity.val, initial.val, floor.val, ceiling.map (·.val)⟩).map Subtype.val ⦄ := by
  unfold rtt.TcpConfig.new
  cases ceiling <;> repeat' split
  all_goals simp only [spec_ok, config, Option.map_none, Option.map_some]
  all_goals rw [RttFacts.check_raw]
  all_goals split <;> simp_all [RttSpec.Tcp.Config.Valid]
  all_goals scalar_tac

theorem config_default_spec :
    rtt.TcpConfig.Insts.CoreDefaultDefault.default ⦃ result => config result = {} ⦄ := by
  simp [rtt.TcpConfig.Insts.CoreDefaultDefault.default, config]

attribute [local step] timeout_spec

theorem tcp_new_spec (cfg : rtt.TcpConfig) (valid : (config cfg).Valid) :
    rtt.Tcp.new cfg ⦃ result => tcp result = RttSpec.FiniteTcp.initial ⟨config cfg, valid⟩ ⦄ := by
  unfold rtt.Tcp.new
  step* by scalar_tac
  all_goals simp_all [tcp, RttSpec.FiniteTcp.initial, config]

theorem tcp_measure_spec (cfg : rtt.TcpConfig) (before : rtt.Tcp) (value : U64)
    (valid : (config cfg).Valid) (bounded : (tcp before).Bounded) :
    rtt.Tcp.measure cfg before value ⦃ result =>
      tcp result = RttSpec.FiniteTcp.measure ⟨config cfg, valid⟩ (tcp before) value.val ⦄ := by
  have ready : (match before.estimate with
      | none => rtt.first value
      | some old => rtt.next old value) ⦃ result =>
        estimate result = RttSpec.Precision.update (tcp before).estimate value.val ⦄ := by
    cases h : before.estimate with
    | none => simpa [tcp, h, RttSpec.Precision.update] using first_spec value
    | some old =>
      have oldBound : (estimate old).Bounded := bounded.2.2 (estimate old) (by simp [tcp, h])
      simpa [tcp, h, RttSpec.Precision.update] using next_spec old value oldBound
  obtain ⟨updated, hu, huv⟩ := TableProofs.ok_of_spec ready
  have updatedBound : (estimate updated).Bounded := by
    rw [huv]
    exact (RttSpec.FiniteTcp.measure_bounded ⟨config cfg, valid⟩ (tcp before) value.val
      bounded (by unfold RttSpec.clockLimit; scalar_tac)).2.2 _ rfl
  obtain ⟨duration, hd, hdv⟩ := TableProofs.ok_of_spec (timeout_spec cfg updated valid updatedBound)
  unfold rtt.Tcp.measure
  cases h : before.estimate <;> simp only [h] at hu ⊢ <;> rw [hu]
  all_goals simp only [bind_ok, hd, spec_ok]
  all_goals simp [tcp, RttSpec.FiniteTcp.measure, huv, hdv]

attribute [local step] tcp_measure_spec

theorem tcp_observe_spec (cfg : rtt.TcpConfig) (before : rtt.Tcp) (observation : rtt.TcpSample)
    (valid : (config cfg).Valid) (bounded : (tcp before).Bounded) :
    rtt.Tcp.observe cfg before observation ⦃ result =>
      tcp result = RttSpec.FiniteTcp.observe ⟨config cfg, valid⟩ (tcp before) (sample observation) ⦄ := by
  obtain ⟨allowed, ha, hav⟩ := TableProofs.ok_of_spec (eligible_spec observation)
  unfold rtt.Tcp.observe
  simp only [ha, bind_ok, hav]
  by_cases h : (sample observation).Eligible
  · have chronology := h.1
    simp only [sample] at chronology
    simp only [h, decide_true, ↓reduceIte]
    step* by scalar_tac
    all_goals simp_all [RttSpec.FiniteTcp.observe, sample]
  · simp [h, RttSpec.FiniteTcp.observe]

theorem tcp_expire_spec (cfg : rtt.TcpConfig) (before : rtt.Tcp) (syn : Bool)
    (valid : (config cfg).Valid) (bounded : (tcp before).Bounded) :
    rtt.Tcp.expire cfg before syn ⦃ result =>
      tcp result = RttSpec.FiniteTcp.expire ⟨config cfg, valid⟩ (tcp before) syn ⦄ := by
  have bound := bounded.1
  simp only [tcp, RttSpec.clockLimit] at bound
  simp only [RttFacts.expire_eq]
  unfold rtt.Tcp.expire
  step* by scalar_tac
  all_goals split
  all_goals step* by scalar_tac
  all_goals cases h : cfg.maximum <;>
    simp_all [tcp, config,
      RttSpec.clockLimit] <;> scalar_tac

theorem tcp_begin_data_spec (before : rtt.Tcp) :
    rtt.Tcp.begin_data before ⦃ result => tcp result = RttSpec.FiniteTcp.beginData (tcp before) ⦄ := by
  unfold rtt.Tcp.begin_data
  cases h : before.short_syn_timeout <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · simp [tcp, RttSpec.FiniteTcp.beginData, h]
  · step* by scalar_tac
    all_goals simp_all [tcp, RttSpec.FiniteTcp.beginData]

theorem tcp_clear_spec (before : rtt.Tcp) (forget : Bool) :
    rtt.Tcp.clear before forget ⦃ result => tcp result = RttSpec.FiniteTcp.clear (tcp before) forget ⦄ := by
  unfold rtt.Tcp.clear
  cases forget
  · simp [RttSpec.FiniteTcp.clear]
  · simp only [↓reduceIte]
    split
    · have h : before.backoffs.val < 2 := by scalar_tac
      simp [tcp, RttSpec.FiniteTcp.clear, show ¬ 2 ≤ before.backoffs.val by omega]
    · have h : 2 ≤ before.backoffs.val := by scalar_tac
      simp [tcp, RttSpec.FiniteTcp.clear, h]

theorem tcp_rto_spec (before : rtt.Tcp) :
    rtt.Tcp.impl.rto before ⦃ result => result.val = (tcp before).rto ⦄ := by
  simp [rtt.Tcp.impl.rto, tcp]

theorem tcp_retransmit_spec (before : rtt.Tcp) (now last : U64) (bounded : (tcp before).Bounded) :
    rtt.Tcp.may_retransmit before now last ⦃ result =>
      result = RttSpec.Tcp.mayRetransmit now.val last.val (tcp before).rto ⦄ := by
  have bound := bounded.1
  simp only [tcp, RttSpec.clockLimit] at bound
  unfold rtt.Tcp.may_retransmit
  step* by scalar_tac
  all_goals simp_all [RttSpec.Tcp.mayRetransmit, tcp]
  all_goals rfl

theorem deadline_spec (time : U128) (idle : U64) :
    rtt.deadline time idle ⦃ result => outcome result =
      if time.val < idle.val then .deadline time.val else .lifetime idle.val ⦄ := by
  unfold rtt.deadline
  step* +splitIte by scalar_tac
  all_goals simp_all [outcome]
  all_goals scalar_tac

attribute [local step] deadline_spec

theorem tcp_timer_spec (before : rtt.Tcp) (running : Option U64) (now idle : U64)
    (action : rtt.TcpTimerEvent) (bounded : (tcp before).Bounded) :
    rtt.Tcp.timer before running now idle action ⦃ result => result.map outcome =
      RttSpec.FiniteTcp.timer (running.map (·.val)) now.val (tcp before).rto idle.val (event action) ⦄ := by
  have bound := bounded.1
  simp only [tcp, RttSpec.clockLimit] at bound
  unfold rtt.Tcp.timer
  cases action <;> cases running <;> step* +splitIte by scalar_tac
  all_goals simp_all [RttSpec.FiniteTcp.timer, RttSpec.Tcp.timer, event, tcp]

theorem tcp_smoothed_spec (before : rtt.Tcp) (bounded : (tcp before).Bounded) :
    rtt.Tcp.smoothed_rtt before ⦃ result => result.map (·.val) =
      (tcp before).estimate.map (fun bounds => RttSpec.ceilDiv bounds.smoothed.upper RttSpec.Precision.scale) ⦄ := by
  unfold rtt.Tcp.smoothed_rtt
  cases h : before.estimate with
  | none => simp [tcp, h]
  | some bounds =>
    have hb : (estimate bounds).Bounded := bounded.2.2 (estimate bounds) (by simp [tcp, h])
    simp only [RttSpec.Precision.Estimate.Bounded, estimate, interval,
      RttSpec.Precision.endpointLimit, RttSpec.Precision.scale] at hb
    simp only [rtt.SCALE]
    step* by scalar_tac
    all_goals simp_all [tcp, estimate, interval, RttSpec.ceilDiv, RttSpec.Precision.scale]
    all_goals scalar_tac

theorem eligible_matches_spec (test : rtt.Eligible) (observation : rtt.TcpSample) :
    rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample.matches test observation ⦃
      result => result = decide (sample observation).Eligible ⦄ := by
  simpa [rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample.matches] using eligible_spec observation

theorem select_tcp_spec {N : Usize} (available : table.Table rtt.TcpSample Unit N) :
    rtt.select_tcp available ⦃ result => result.map (·.val) = available.rows.val.findIdx?
      (TableProofs.hit (fun observation => decide (sample observation).Eligible)) ⦄ := by
  have pure : TableProofs.Pure rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample ()
      (fun observation => decide (sample observation).Eligible) := by
    intro observation
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (eligible_matches_spec () observation)
    simpa only [hv] using hr
  obtain ⟨result, hr, hv⟩ := TableProofs.find_spec
    rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample available () _ pure
  unfold rtt.select_tcp
  rw [hr]
  simpa only [spec_ok] using hv

theorem tcp_bounds (cfg : rtt.TcpConfig) (valid : (config cfg).Valid) :
    (rtt.Tcp.new cfg ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before observation, (tcp before).Bounded →
      rtt.Tcp.observe cfg before observation ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before syn, (tcp before).Bounded →
      rtt.Tcp.expire cfg before syn ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before, (tcp before).Bounded →
      rtt.Tcp.begin_data before ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before forget, (tcp before).Bounded →
      rtt.Tcp.clear before forget ⦃ result => (tcp result).Bounded ⦄) := by
  have cfgFits : (config cfg).Representable := by
    cases h : cfg.maximum <;>
      simp [config, RttSpec.Tcp.Config.Representable, RttSpec.clockLimit, h] <;> scalar_tac
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_new_spec cfg valid)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.initial_bounded ⟨config cfg, valid⟩ cfgFits
  · intro before observation bounded
    have sampleFits : (sample observation).Representable := by
      simp only [sample, RttSpec.Tcp.Sample.Representable, RttSpec.clockLimit]
      scalar_tac
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_observe_spec cfg before observation valid bounded)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.observe_bounded ⟨config cfg, valid⟩ (tcp before) _ bounded sampleFits
  · intro before syn bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_expire_spec cfg before syn valid bounded)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.expire_bounded ⟨config cfg, valid⟩ (tcp before) syn bounded
  · intro before bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_begin_data_spec before)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.beginData_bounded (tcp before) bounded
  · intro before forget bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_clear_spec before forget)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.clear_bounded (tcp before) forget bounded

#print axioms tcp_bounds

#print axioms tcp_timer_spec
#print axioms tcp_smoothed_spec
#print axioms select_tcp_spec

#print axioms tcp_measure_spec
#print axioms tcp_observe_spec
#print axioms tcp_expire_spec
#print axioms tcp_begin_data_spec
#print axioms tcp_clear_spec
#print axioms tcp_retransmit_spec

#print axioms timeout_spec
#print axioms config_new_spec
#print axioms next_spec
#print axioms limit_duration_spec
#print axioms first_spec
#print axioms eligible_spec

end RttProofs
