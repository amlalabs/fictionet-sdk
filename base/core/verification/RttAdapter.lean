module

public import RttProofs

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core RttProofs

namespace RttAdapter

def word (width : UScalarTy) (value : Nat) : UScalar width :=
  ⟨BitVec.ofNat _ value⟩

theorem word_val (width : UScalarTy) (value : Nat) :
    (word width value).val = value % 2^width.numBits := by
  rfl

def encodeRows {K V : Type} (entries : List (K × V)) :
    Option (Σ N : Usize, table.Table K V N) :=
  if fits : entries.length < RttSpec.bufferLimit then
    some ⟨word .Usize entries.length,
      { rows := Aeneas.Std.Array.from (entries.map some) (by
          simp only [List.length_map, word_val, UScalarTy.Usize_numBits_eq]
          exact (Nat.mod_eq_of_lt fits).symm) }⟩
  else none

theorem rows_encoding {K V : Type} (entries : List (K × V))
    (fits : entries.length < RttSpec.bufferLimit) :
    ∃ N storage, encodeRows entries = some ⟨N, storage⟩ ∧ storage.rows.val = entries.map some := by
  simp only [encodeRows, fits, ↓reduceDIte]
  refine ⟨_, _, rfl, ?_⟩
  simp only [Aeneas.Std.Array.from_val]

def encodeConfig (cfg : RttSpec.Tcp.Config) : rtt.TcpConfig :=
  ⟨word .U64 cfg.granularity, word .U64 cfg.initialRto,
    word .U64 cfg.minimum, cfg.maximum.map (word .U64)⟩

def encodeInterval (bounds : RttSpec.Precision.Interval) : rtt.Interval :=
  ⟨word .U128 bounds.lower, word .U128 bounds.upper⟩

def encodeEstimate (bounds : RttSpec.Precision.Estimate) : rtt.Estimate :=
  ⟨encodeInterval bounds.smoothed, encodeInterval bounds.variation⟩

def encodeTcp (before : RttSpec.FiniteTcp.State) : rtt.Tcp :=
  ⟨before.estimate.map encodeEstimate, word .U128 before.rto,
    word .U8 before.backoffs, before.shortSynTimeout⟩

def encodeSample (observation : RttSpec.Tcp.Sample) : rtt.TcpSample :=
  ⟨word .U64 observation.sentAt, word .U64 observation.acknowledgedAt,
    observation.retransmitted, observation.timestampDisambiguated⟩

def encodeEvent : RttSpec.Tcp.TimerEvent → rtt.TcpTimerEvent
  | .dataSent => .DataSent
  | .acknowledgment newData outstanding => .Acknowledgment newData outstanding
  | .restartedAfterExpiry => .RestartedAfterExpiry

def fromResult (decode : α → β) (fallback : β) (action : Result α) : β :=
  ((Option.ofResult action).map decode).getD fallback

@[simp] theorem fromResult_ok (decode : α → β) (fallback : β) (value : α) :
    fromResult decode fallback (ok value) = decode value := by rfl

theorem config_roundtrip (cfg : RttSpec.Tcp.Config) (fits : cfg.Representable) :
    config (encodeConfig cfg) = cfg := by
  rcases fits with ⟨granularity, initial, floor, ceiling⟩
  unfold RttSpec.clockLimit at *
  have hg := Nat.mod_eq_of_lt granularity
  have hi := Nat.mod_eq_of_lt initial
  have hf := Nat.mod_eq_of_lt floor
  cases h : cfg.maximum with
  | none => cases cfg; simp_all [encodeConfig, config, word_val]
  | some cap =>
    have hc := Nat.mod_eq_of_lt (ceiling cap h)
    cases cfg; simp_all [encodeConfig, config, word_val]

theorem estimate_roundtrip (bounds : RttSpec.Precision.Estimate) (fits : bounds.Bounded) :
    estimate (encodeEstimate bounds) = bounds := by
  rcases fits with ⟨lo, hi, vlo, vhi⟩
  simp only [RttSpec.Precision.endpointLimit, RttSpec.Precision.scale] at lo hi vlo vhi
  have a : bounds.smoothed.lower < 2^128 := by omega
  have b : bounds.smoothed.upper < 2^128 := by omega
  have c : bounds.variation.lower < 2^128 := by omega
  have d : bounds.variation.upper < 2^128 := by omega
  cases bounds with
  | mk smoothed variation =>
    cases smoothed; cases variation
    simp_all [encodeEstimate, encodeInterval, estimate, interval, word_val, Nat.mod_eq_of_lt]

theorem tcp_roundtrip (before : RttSpec.FiniteTcp.State) (fits : before.Bounded) :
    tcp (encodeTcp before) = before := by
  have hr : before.rto < 2^128 := by have := fits.1; unfold RttSpec.clockLimit at *; omega
  have hc : before.backoffs < 2^8 := by have := fits.2.1; omega
  have hm : before.estimate.map (fun bounds => estimate (encodeEstimate bounds)) = before.estimate := by
    cases h : before.estimate with
    | none => simp
    | some bounds => simp [estimate_roundtrip bounds (fits.2.2 bounds h)]
  cases before
  simp_all [encodeTcp, tcp, word_val, Option.map_map, Function.comp_def]

theorem sample_roundtrip (observation : RttSpec.Tcp.Sample) (fits : observation.Representable) :
    sample (encodeSample observation) = observation := by
  have a := fits.1
  have b := fits.2
  unfold RttSpec.clockLimit at a b
  cases observation
  simp_all [sample, encodeSample, word_val, Nat.mod_eq_of_lt]

theorem event_roundtrip (action : RttSpec.Tcp.TimerEvent) : event (encodeEvent action) = action := by
  cases action <;> rfl

def sampleRows {N : Usize} (available : table.Table rtt.TcpSample Unit N) :
    List (Option RttSpec.Tcp.Sample) :=
  available.rows.val.map (fun row => row.map (fun entry => sample entry.1))

def encodeSamples (available : List RttSpec.Tcp.Sample) :
    Option (Σ N : Usize, table.Table rtt.TcpSample Unit N) :=
  if fits : available.length < RttSpec.bufferLimit then
    some ⟨word .Usize available.length,
      { rows := Aeneas.Std.Array.from (available.map (fun observation => some (encodeSample observation, ()))) (by
          simp only [List.length_map, word_val, UScalarTy.Usize_numBits_eq]
          exact (Nat.mod_eq_of_lt fits).symm) }⟩
  else none

def selectSamples (available : List RttSpec.Tcp.Sample) : List RttSpec.Tcp.Sample :=
  match encodeSamples available with
  | none => []
  | some ⟨_, storage⟩ =>
    fromResult (fun selected =>
      (selected.bind (fun index => storage.rows.val[index.val]?.join.map (fun entry => sample entry.1))).toList)
      [] (rtt.select_tcp storage)

theorem select_rows {N : Usize} (storage : table.Table rtt.TcpSample Unit N) :
    RttSpec.Tcp.Selection ((sampleRows storage).filterMap id)
      (fromResult (fun selected =>
        (selected.bind (fun index => storage.rows.val[index.val]?.join.map (fun entry => sample entry.1))).toList)
        [] (rtt.select_tcp storage)) := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (select_tcp_spec storage)
  have predicate : (fun row : Option (rtt.TcpSample × Unit) =>
      (row.map (fun entry => sample entry.1)).any (fun observation => decide observation.Eligible)) =
      TableProofs.hit (fun observation => decide (sample observation).Eligible) := by
    funext row
    cases row <;> rfl
  have found : result.map (·.val) = (sampleRows storage).findIdx?
      (fun row => row.any (fun observation => decide observation.Eligible)) := by
    simpa [sampleRows, List.findIdx?_map, Function.comp_def, predicate] using hv
  have lookup : RttFacts.selectedAt (sampleRows storage) (result.map (·.val)) =
      (result.bind (fun index => storage.rows.val[index.val]?.join.map (fun entry => sample entry.1))).toList := by
    cases result with
    | none => rfl
    | some index =>
      simp only [RttFacts.selectedAt, sampleRows, Option.map_some, Option.bind_some, List.getElem?_map]
      cases h : storage.rows.val[index.val]? with
      | none => rfl
      | some row => cases row <;> rfl
  simpa only [hr, fromResult_ok, ← lookup, found] using RttFacts.first_selection (sampleRows storage)

def tcpImplementation : RttSpec.TcpImplementation where
  check cfg := fromResult (fun result => result.map config) none
    (rtt.TcpConfig.new (word .U64 cfg.granularity) (word .U64 cfg.initialRto)
      (word .U64 cfg.minimum) (cfg.maximum.map (word .U64)))
  initial cfg := fromResult tcp {} (rtt.Tcp.new (encodeConfig cfg.val))
  observe cfg before observation := fromResult tcp {}
    (rtt.Tcp.observe (encodeConfig cfg.val) (encodeTcp before) (encodeSample observation))
  select := selectSamples
  expire cfg before syn := fromResult tcp {}
    (rtt.Tcp.expire (encodeConfig cfg.val) (encodeTcp before) syn)
  beginData before := fromResult tcp {} (rtt.Tcp.begin_data (encodeTcp before))
  clear before forget := fromResult tcp {} (rtt.Tcp.clear (encodeTcp before) forget)
  mayRetransmit now last duration := fromResult id false
    (rtt.Tcp.may_retransmit (encodeTcp { rto := duration }) (word .U64 now) (word .U64 last))
  timer running now duration idle action := fromResult (fun result => result.map outcome) none
    (rtt.Tcp.timer (encodeTcp { rto := duration }) (running.map (word .U64))
      (word .U64 now) (word .U64 idle) (encodeEvent action))

theorem tcp_check (cfg : RttSpec.Tcp.Config) (fits : cfg.Representable) :
    tcpImplementation.check cfg = (RttSpec.Tcp.Config.check cfg).map Subtype.val := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (config_new_spec
    (word .U64 cfg.granularity) (word .U64 cfg.initialRto) (word .U64 cfg.minimum)
    (cfg.maximum.map (word .U64)))
  have roundtrip := config_roundtrip cfg fits
  simp only [encodeConfig, config, Option.map_map] at roundtrip
  simpa [tcpImplementation, hr, roundtrip] using hv

theorem tcp_select (available : List RttSpec.Tcp.Sample) (lengthFits : available.length < RttSpec.bufferLimit)
    (fits : ∀ observation ∈ available, observation.Representable) :
    RttSpec.Tcp.Selection available (tcpImplementation.select available) := by
  let stored := Aeneas.Std.Array.from (available.map (fun observation => some (encodeSample observation, ())))
    (show (available.map (fun observation => some (encodeSample observation, ()))).length =
      (word .Usize available.length).val by
        simp only [List.length_map, word_val, UScalarTy.Usize_numBits_eq]
        exact (Nat.mod_eq_of_lt lengthFits).symm)
  let storage : table.Table rtt.TcpSample Unit (word .Usize available.length) := ⟨stored⟩
  have view : sampleRows storage = available.map some := by
    simp only [sampleRows, storage, stored, Array.from_val, List.map_map]
    apply List.map_congr_left
    intro observation member
    simp only [Function.comp_apply, Option.map_some, sample_roundtrip observation (fits observation member)]
  have selected := select_rows storage
  rw [view] at selected
  simpa [tcpImplementation, selectSamples, encodeSamples, lengthFits, storage, stored] using selected

theorem tcp_initial (cfg : RttSpec.Tcp.Config.Checked) (fits : cfg.val.Representable) :
    tcpImplementation.initial cfg = RttSpec.FiniteTcp.initial cfg := by
  have hc := config_roundtrip cfg.val fits
  have valid : (config (encodeConfig cfg.val)).Valid := by rw [hc]; exact cfg.property
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_new_spec (encodeConfig cfg.val) valid)
  have checked : (⟨config (encodeConfig cfg.val), valid⟩ : RttSpec.Tcp.Config.Checked) = cfg :=
    Subtype.ext hc
  simpa [tcpImplementation, hr, checked] using hv

theorem tcp_observe (cfg : RttSpec.Tcp.Config.Checked) (before : RttSpec.FiniteTcp.State)
    (observation : RttSpec.Tcp.Sample) (cfgFits : cfg.val.Representable)
    (bounded : before.Bounded) (fits : observation.Representable) :
    tcpImplementation.observe cfg before observation = RttSpec.FiniteTcp.observe cfg before observation := by
  have hc := config_roundtrip cfg.val cfgFits
  have hb := tcp_roundtrip before bounded
  have hs := sample_roundtrip observation fits
  have valid : (config (encodeConfig cfg.val)).Valid := by rw [hc]; exact cfg.property
  have encodedBound : (tcp (encodeTcp before)).Bounded := by rw [hb]; exact bounded
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec
    (tcp_observe_spec (encodeConfig cfg.val) (encodeTcp before) (encodeSample observation) valid encodedBound)
  have checked : (⟨config (encodeConfig cfg.val), valid⟩ : RttSpec.Tcp.Config.Checked) = cfg := Subtype.ext hc
  simpa [tcpImplementation, hr, checked, hb, hs] using hv

theorem tcp_expire (cfg : RttSpec.Tcp.Config.Checked) (before : RttSpec.FiniteTcp.State)
    (syn : Bool) (cfgFits : cfg.val.Representable) (bounded : before.Bounded) :
    tcpImplementation.expire cfg before syn = RttSpec.FiniteTcp.expire cfg before syn := by
  have hc := config_roundtrip cfg.val cfgFits
  have hb := tcp_roundtrip before bounded
  have valid : (config (encodeConfig cfg.val)).Valid := by rw [hc]; exact cfg.property
  have encodedBound : (tcp (encodeTcp before)).Bounded := by rw [hb]; exact bounded
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec
    (tcp_expire_spec (encodeConfig cfg.val) (encodeTcp before) syn valid encodedBound)
  have checked : (⟨config (encodeConfig cfg.val), valid⟩ : RttSpec.Tcp.Config.Checked) = cfg := Subtype.ext hc
  simpa [tcpImplementation, hr, checked, hb] using hv

theorem tcp_beginData (before : RttSpec.FiniteTcp.State) (bounded : before.Bounded) :
    tcpImplementation.beginData before = RttSpec.FiniteTcp.beginData before := by
  have hb := tcp_roundtrip before bounded
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_begin_data_spec (encodeTcp before))
  simpa [tcpImplementation, hr, hb] using hv

theorem tcp_clear (before : RttSpec.FiniteTcp.State) (forget : Bool) (bounded : before.Bounded) :
    tcpImplementation.clear before forget = RttSpec.FiniteTcp.clear before forget := by
  have hb := tcp_roundtrip before bounded
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_clear_spec (encodeTcp before) forget)
  simpa [tcpImplementation, hr, hb] using hv

theorem tcp_retransmit (now last duration : Nat) (nowFits : now < RttSpec.clockLimit)
    (lastFits : last < RttSpec.clockLimit) (durationFits : duration ≤ RttSpec.clockLimit) :
    tcpImplementation.mayRetransmit now last duration = RttSpec.Tcp.mayRetransmit now last duration := by
  have bounded : ({ rto := duration } : RttSpec.FiniteTcp.State).Bounded :=
    ⟨durationFits, by simp, by simp⟩
  have hb := tcp_roundtrip _ bounded
  have encodedBound : (tcp (encodeTcp { rto := duration })).Bounded := by rw [hb]; exact bounded
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec
    (tcp_retransmit_spec (encodeTcp { rto := duration }) (word .U64 now) (word .U64 last) encodedBound)
  unfold RttSpec.clockLimit at nowFits lastFits
  simpa [tcpImplementation, hr, hb, word_val, Nat.mod_eq_of_lt nowFits,
    Nat.mod_eq_of_lt lastFits] using hv

theorem tcp_timer (running : Option Nat) (now duration idle : Nat) (action : RttSpec.Tcp.TimerEvent)
    (runningFits : ∀ time, running = some time → time < RttSpec.clockLimit)
    (nowFits : now < RttSpec.clockLimit) (durationFits : duration ≤ RttSpec.clockLimit)
    (idleFits : idle < RttSpec.clockLimit) :
    tcpImplementation.timer running now duration idle action =
      RttSpec.FiniteTcp.timer running now duration idle action := by
  have bounded : ({ rto := duration } : RttSpec.FiniteTcp.State).Bounded :=
    ⟨durationFits, by simp, by simp⟩
  have hb := tcp_roundtrip _ bounded
  have encodedBound : (tcp (encodeTcp { rto := duration })).Bounded := by rw [hb]; exact bounded
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec
    (tcp_timer_spec (encodeTcp { rto := duration }) (running.map (word .U64))
      (word .U64 now) (word .U64 idle) (encodeEvent action) encodedBound)
  have old : (running.map (word .U64)).map (·.val) = running := by
    cases h : running with
    | none => rfl
    | some value =>
      have fits := runningFits value h
      unfold RttSpec.clockLimit at fits
      simp [word_val, Nat.mod_eq_of_lt fits]
  unfold RttSpec.clockLimit at nowFits idleFits
  simpa [tcpImplementation, hr, hb, old, event_roundtrip, word_val,
    Nat.mod_eq_of_lt nowFits, Nat.mod_eq_of_lt idleFits] using hv

#print axioms tcp_check
#print axioms tcp_initial
#print axioms tcp_observe
#print axioms tcp_expire
#print axioms tcp_retransmit
#print axioms tcp_timer
#print axioms tcp_select

end RttAdapter
