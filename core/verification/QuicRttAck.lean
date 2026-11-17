module

public import QuicRttProofs

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_core QuicRttProofs

namespace QuicRttAck

def numberRows {V : Type} (rows : List (Option (U64 × V))) : List Nat :=
  rows.filterMap fun row => row.map (fun entry => entry.1.val)

def numbers {N : Usize} (available : table.Table U64 Unit N) : List Nat :=
  numberRows available.rows.val

def packetRows (rows : List (Option (U64 × rtt.quic.Packet))) : List RttSpec.Quic.Packet :=
  rows.filterMap fun row => row.map (fun entry => packet entry.1 entry.2)

def observation {A P S : Usize} (ack : rtt.quic.Ack A P S) : RttSpec.Quic.Ack :=
  ⟨space ack.space, ack.path.val, ack.largest.val, numbers ack.numbers, numbers ack.previous,
    packetRows ack.sent.rows.val, ack.received_at.val, ack.processed_at.val,
    ack.delayed_for_keys, ack.confirmed, ack.delay.val, ack.max_ack_delay.val,
    ack.client, ack.peer_validated⟩

theorem number_matches_spec (wanted key : U64) :
    rtt.quic.Number.Insts.Fictionet_coreTableMatchesU64.matches wanted key ⦃
      result => result = decide (wanted.val = key.val) ⦄ := by
  simp only [rtt.quic.Number.Insts.Fictionet_coreTableMatchesU64.matches, spec_ok,
    UScalar.eq_equiv]

theorem above_matches_spec (wanted key : U64) :
    rtt.quic.Above.Insts.Fictionet_coreTableMatchesU64.matches wanted key ⦃
      result => result = decide (wanted.val < key.val) ⦄ := by
  simp only [rtt.quic.Above.Insts.Fictionet_coreTableMatchesU64.matches, spec_ok,
    UScalar.lt_equiv]

private theorem search_rows {V : Type} (rows : List (Option (U64 × V))) (p : Nat → Bool) :
    (rows.findIdx? (TableProofs.hit fun key => p key.val)).isSome =
      (numberRows rows).any p := by
  rw [List.findIdx?_isSome]
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | none => simpa [numberRows, TableProofs.hit] using ih
    | some entry => simpa [numberRows, TableProofs.hit] using congrArg (p entry.1.val || ·) ih

theorem find_number_spec {V : Type} {N : Usize} (available : table.Table U64 V N) (wanted : U64) :
    table.Table.find rtt.quic.Number.Insts.Fictionet_coreTableMatchesU64 available wanted ⦃
      result => result.map (·.val) = available.rows.val.findIdx?
        (TableProofs.hit fun key => decide (wanted.val = key.val)) ∧
      result.isSome = decide (wanted.val ∈ numberRows available.rows.val) ⦄ := by
  have pure : TableProofs.Pure rtt.quic.Number.Insts.Fictionet_coreTableMatchesU64 wanted
      (fun key => decide (wanted.val = key.val)) := by
    intro key
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (number_matches_spec wanted key)
    simpa only [hv] using hr
  obtain ⟨result, hr, hv⟩ := TableProofs.find_spec
    rtt.quic.Number.Insts.Fictionet_coreTableMatchesU64 available wanted _ pure
  rw [hr]
  simp only [spec_ok]
  refine ⟨hv, ?_⟩
  have some := congrArg Option.isSome hv
  simp only [Option.isSome_map] at some
  rw [search_rows available.rows.val (fun n => decide (wanted.val = n))] at some
  simpa [List.any_eq] using some

theorem find_above_spec {N : Usize} (available : table.Table U64 Unit N) (wanted : U64) :
    table.Table.find rtt.quic.Above.Insts.Fictionet_coreTableMatchesU64 available wanted ⦃
      result => result.isSome = (numbers available).any (fun number => decide (wanted.val < number)) ⦄ := by
  have pure : TableProofs.Pure rtt.quic.Above.Insts.Fictionet_coreTableMatchesU64 wanted
      (fun key => decide (wanted.val < key.val)) := by
    intro key
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (above_matches_spec wanted key)
    simpa only [hv] using hr
  obtain ⟨result, hr, hv⟩ := TableProofs.find_spec
    rtt.quic.Above.Insts.Fictionet_coreTableMatchesU64 available wanted _ pure
  rw [hr]
  simp only [spec_ok]
  have some := congrArg Option.isSome hv
  simp only [Option.isSome_map] at some
  rw [search_rows available.rows.val (fun n => decide (wanted.val < n))] at some
  exact some

def stats (summary : rtt.quic.Acknowledged) : Bool × Bool := ⟨summary.any, summary.eliciting⟩

def aggregate (summary : Bool × Bool) : rtt.quic.Acknowledged := ⟨summary.1, summary.2⟩

def foldStep {A P : Usize} (context : rtt.quic.Newly A P)
    (acc : rtt.quic.Acknowledged) (key : U64) (record : rtt.quic.Packet) : rtt.quic.Acknowledged :=
  aggregate (QuicRttFacts.statsStep (numbers context.numbers) (numbers context.previous)
    (stats acc) (packet key record))

theorem newly_row_spec {A P : Usize} (context : rtt.quic.Newly A P)
    (acc : rtt.quic.Acknowledged) (key : U64) (record : rtt.quic.Packet) :
    rtt.quic.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged.row context acc key record =
      ok (foldStep context acc key record) := by
  obtain ⟨known, hk, _, hkv⟩ := TableProofs.ok_of_spec (find_number_spec context.numbers key)
  obtain ⟨old, ho, _, hov⟩ := TableProofs.ok_of_spec (find_number_spec context.previous key)
  unfold rtt.quic.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged.row
  simp only [hk, ho, bind_ok]
  cases known <;> cases old <;>
    simp_all [foldStep, aggregate, stats, QuicRttFacts.statsStep, numbers, packet,
      core.option.Option.is_none, core.option.Option.is_some]

private theorem fold_rows {A P : Usize} (context : rtt.quic.Newly A P)
    (rows : List (Option (U64 × rtt.quic.Packet))) (acc : rtt.quic.Acknowledged) :
    stats (rows.foldl (TableProofs.foldRow (foldStep context)) acc) =
      (packetRows rows).foldl
        (QuicRttFacts.statsStep (numbers context.numbers) (numbers context.previous)) (stats acc) := by
  induction rows generalizing acc with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | none => simpa [TableProofs.foldRow, packetRows] using ih acc
    | some entry =>
      simpa [TableProofs.foldRow, packetRows, foldStep, aggregate, stats] using
        ih (foldStep context acc entry.1 entry.2)

theorem stats_spec {A P S : Usize} (ack : rtt.quic.Ack A P S) :
    table.Table.fold (rtt.quic.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged A P)
      ack.sent ⟨ack.numbers, ack.previous⟩ ⟨false, false⟩ ⦃ result =>
        stats result = (!(RttSpec.Quic.newlyAcknowledged (observation ack)).isEmpty,
          (RttSpec.Quic.newlyAcknowledged (observation ack)).any (·.eliciting)) ⦄ := by
  have pure : TableProofs.PureFold
      (rtt.quic.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged A P)
      ⟨ack.numbers, ack.previous⟩ (foldStep ⟨ack.numbers, ack.previous⟩) := by
    intro acc key record
    exact newly_row_spec _ acc key record
  rw [TableProofs.fold_spec _ _ _ _ pure]
  simp only [spec_ok]
  rw [fold_rows (⟨ack.numbers, ack.previous⟩ : rtt.quic.Newly A P) ack.sent.rows.val ⟨false, false⟩]
  rw [QuicRttFacts.stats_fold]
  simp only [stats, Bool.false_or]
  rfl

private theorem packet_at_find (rows : List (Option (U64 × rtt.quic.Packet))) (wanted : U64) :
    ((rows.findIdx? (TableProofs.hit fun key => decide (wanted.val = key.val))).bind
      fun index => (rows[index]?).bind fun row => row.map (fun entry => packet entry.1 entry.2)) =
      (packetRows rows).find? (QuicRttFacts.packetPredicate wanted.val) := by
  unfold packetRows
  rw [List.find?_filterMap]
  have predicate : (fun row : Option (U64 × rtt.quic.Packet) =>
      (row.map (fun entry => packet entry.1 entry.2)).any
        (QuicRttFacts.packetPredicate wanted.val)) =
      TableProofs.hit (fun key => decide (wanted.val = key.val)) := by
    funext row
    cases row with
    | none => rfl
    | some entry =>
      apply Bool.eq_iff_iff.mpr
      simp only [TableProofs.hit, Option.map_some, Option.any_some, packet,
        QuicRttFacts.packetPredicate, Nat.beq_eq_true_eq, decide_eq_true_eq]
      exact eq_comm
  rw [predicate, List.find?_eq_bind_findIdx?_getElem?]
  simp only [Option.bind_assoc]

theorem sample_spec {A P S : Usize} (ack : rtt.quic.Ack A P S) (eliciting : Bool)
    (computed : (RttSpec.Quic.newlyAcknowledged (observation ack)).any (·.eliciting) = eliciting) :
    rtt.quic.sample ack eliciting ⦃ result =>
      result.map (·.val) = RttSpec.Quic.sample (observation ack) ⦄ := by
  obtain ⟨known, hk, hki, hkv⟩ := TableProofs.ok_of_spec (find_number_spec ack.numbers ack.largest)
  obtain ⟨above, ha, hav⟩ := TableProofs.ok_of_spec (find_above_spec ack.numbers ack.largest)
  obtain ⟨old, ho, hoi, hov⟩ := TableProofs.ok_of_spec (find_number_spec ack.previous ack.largest)
  obtain ⟨sent, hs, hsv, hsent⟩ := TableProofs.ok_of_spec (find_number_spec ack.sent ack.largest)
  have lookup := packet_at_find ack.sent.rows.val ack.largest
  rw [← hsv] at lookup
  simp only [Option.bind_map] at lookup
  clear hki hoi hsv hsent
  unfold rtt.quic.sample
  split
  · have late : (observation ack).receivedAt > (observation ack).processedAt := by
      simp only [observation]; scalar_tac
    simp only [RttSpec.Quic.sample, ite_eq_left late, spec_ok, Option.map_none]
  · have chronology : ¬(observation ack).receivedAt > (observation ack).processedAt := by
      simp only [observation]; scalar_tac
    rw [hk]
    simp only [bind_ok]
    cases known with
    | none =>
      have absent : (observation ack).largest ∉ (observation ack).numbers := by
        simpa [observation, numbers] using hkv.symm
      simp [core.option.Option.is_none, RttSpec.Quic.sample, chronology, absent, spec_ok]
    | some knownAt =>
      have present : (observation ack).largest ∈ (observation ack).numbers := by
        simpa [observation, numbers] using hkv.symm
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [ha]
      simp only [bind_ok]
      cases above with
      | some aboveAt =>
        have tooHigh : (observation ack).numbers.any (fun n => decide ((observation ack).largest < n)) = true := by
          exact hav.symm
        simp [core.option.Option.is_some, RttSpec.Quic.sample, chronology, present, tooHigh, spec_ok]
      | none =>
        have noAbove : (observation ack).numbers.any (fun n => decide ((observation ack).largest < n)) = false := by
          exact hav.symm
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [ho]
        simp only [bind_ok]
        cases old with
        | some oldAt =>
          have previous : (observation ack).largest ∈ (observation ack).previous := by
            simpa [observation, numbers] using hov.symm
          simp [RttSpec.Quic.sample, chronology, present, noAbove, previous, spec_ok]
        | none =>
          have fresh : (observation ack).largest ∉ (observation ack).previous := by
            simpa [observation, numbers] using hov.symm
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          cases eliciting with
          | false =>
            simp [RttSpec.Quic.sample, chronology, present, noAbove, fresh, computed, spec_ok]
          | true =>
            simp only [↓reduceIte]
            have model := QuicRttFacts.sample_admitted (observation ack)
              chronology present noAbove fresh computed
            dsimp only [observation] at model ⊢
            rw [model]
            rw [hs]
            simp only [bind_ok]
            clear hk ha ho hs hkv hav hov computed chronology present noAbove fresh model
            cases sent with
            | none =>
              simp only [Option.bind_none] at lookup
              rw [← lookup]
              simp only [spec_ok, Option.map_none]
            | some position =>
              simp only [Option.bind_some, Function.comp_apply] at lookup
              simp only [TableProofs.get_spec ack.sent position, bind_ok]
              cases row : ack.sent.rows.val[position.val]? with
              | none =>
                simp only [row, Option.bind_none] at lookup
                rw [← lookup]
                simp only [Option.bind_none, spec_ok, Option.map_none]
              | some entry =>
                cases entry with
                | none =>
                  simp only [row, Option.bind_some, Option.map_none] at lookup
                  rw [← lookup]
                  simp only [Option.bind_some, TableProofs.valueOf, spec_ok, Option.map_none]
                | some entry =>
                  simp only [row, Option.bind_some, Option.map_some] at lookup
                  rw [← lookup]
                  simp only [Option.bind_some, TableProofs.valueOf, packet]
                  clear row lookup
                  step* by scalar_tac
                  all_goals simp_all [UScalar.eq_equiv]

theorem receive_spec {A P S : Usize} (before : rtt.quic.Quic)
    (policies : rtt.quic.Choice) (ack : rtt.quic.Ack A P S) :
    rtt.quic.Quic.receive before policies ack ⦃ result =>
      state result = RttSpec.Quic.receive (state before) (choice policies) (observation ack) ⦄ := by
  obtain ⟨summary, hf, hfv⟩ := TableProofs.ok_of_spec (stats_spec ack)
  have eliciting := congrArg Prod.snd hfv
  simp only [stats] at eliciting
  obtain ⟨measured, hm, hmv⟩ := TableProofs.ok_of_spec (sample_spec ack summary.eliciting eliciting.symm)
  have anyNew := congrArg Prod.fst hfv
  simp only [stats] at anyNew
  unfold rtt.quic.Quic.receive
  rw [hf]
  simp only [bind_ok]
  rw [hm]
  simp only [bind_ok]
  unfold RttSpec.Quic.receive
  rw [← hmv, QuicRttFacts.count_form, ← anyNew]
  simp only [observation]
  clear hf hfv hm hmv eliciting anyNew
  cases measured with
  | none =>
    by_cases hclient : ack.client = true <;> by_cases hpeer : ack.peer_validated = true <;>
      by_cases hany : summary.any = true <;>
      simp_all [spec_ok, state]
  | some value =>
    obtain ⟨next, hu, huv⟩ := TableProofs.ok_of_spec
      (update_spec before policies ack.space ack.confirmed value ack.delay ack.max_ack_delay)
    simp only [Option.map_some]
    rw [hu]
    simp only [bind_ok]
    have sameCount : next.count.val = before.count.val := by
      have hc := congrArg RttSpec.Quic.State.count huv
      simpa only [state, QuicRttFacts.update_count] using hc
    rw [← huv]
    clear huv
    by_cases hclient : ack.client = true <;> by_cases hpeer : ack.peer_validated = true <;>
      by_cases hany : summary.any = true <;>
      simp_all [spec_ok, state]

private theorem numbers_fits {N : Usize} (available : table.Table U64 Unit N) :
    (numbers available).length < RttSpec.bufferLimit ∧
      ∀ n ∈ numbers available, n < RttSpec.clockLimit := by
  constructor
  · have lengthBound : (numbers available).length ≤ available.rows.val.length :=
      List.length_filterMap_le _ _
    have capacity : N.val < RttSpec.bufferLimit := by
      simpa only [RttSpec.bufferLimit, UScalarTy.Usize_numBits_eq] using N.hBounds
    rw [TableProofs.rows_length] at lengthBound
    omega
  · intro n member
    obtain ⟨row, _, hr⟩ := List.mem_filterMap.mp member
    cases row with
    | none => simp at hr
    | some entry =>
      have value : entry.1.val = n := by simpa [numbers, numberRows] using hr
      rw [← value]
      exact entry.1.hBounds

theorem observation_representable {A P S : Usize} (ack : rtt.quic.Ack A P S) :
    (observation ack).Representable := by
  have covered := numbers_fits ack.numbers
  have previous := numbers_fits ack.previous
  have sentLength : (packetRows ack.sent.rows.val).length < RttSpec.bufferLimit := by
    have lengthBound : (packetRows ack.sent.rows.val).length ≤ ack.sent.rows.val.length :=
      List.length_filterMap_le _ _
    have capacity : S.val < RttSpec.bufferLimit := by
      simpa only [RttSpec.bufferLimit, UScalarTy.Usize_numBits_eq] using S.hBounds
    rw [TableProofs.rows_length] at lengthBound
    omega
  refine ⟨ack.path.hBounds, ack.largest.hBounds, ack.received_at.hBounds, ack.processed_at.hBounds,
    ack.delay.hBounds, ack.max_ack_delay.hBounds, covered.1, previous.1, sentLength,
    covered.2, previous.2, ?_⟩
  intro record member
  obtain ⟨row, _, hr⟩ := List.mem_filterMap.mp member
  cases row with
  | none => simp at hr
  | some entry =>
    have value : packet entry.1 entry.2 = record := by simpa using hr
    rw [← value]
    exact ⟨entry.1.hBounds, entry.2.path.hBounds, entry.2.sent_at.hBounds⟩

theorem quic_bounds (cfg : rtt.quic.Config) :
    (rtt.quic.Quic.new cfg ⦃ result => (state result).Bounded ⦄) ∧
    (∀ {A P S : Usize} before policies (ack : rtt.quic.Ack A P S), (state before).Bounded →
      rtt.quic.Quic.receive before policies ack ⦃ result => (state result).Bounded ⦄) ∧
    (∀ before newest, (state before).Bounded →
      rtt.quic.Quic.refresh_minimum before newest ⦃ result => (state result).Bounded ⦄) ∧
    (∀ before, (state before).Bounded →
      rtt.quic.Quic.expire before ⦃ result => (state result).Bounded ⦄) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (initial_spec cfg)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.Quic.initial_bounded (config cfg) cfg.initial_rtt.hBounds
  · intro A P S before policies ack bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (receive_spec before policies ack)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.Quic.receive_bounded (state before) (choice policies) (observation ack)
      bounded (observation_representable ack)
  · intro before newest bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (refresh_spec before newest)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.Quic.refresh_bounded (state before) newest.val bounded newest.hBounds
  · intro before bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (expire_spec before bounded)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.Quic.expire_bounded (state before) bounded

#print axioms find_number_spec
#print axioms stats_spec
#print axioms sample_spec
#print axioms receive_spec
#print axioms quic_bounds

end QuicRttAck
