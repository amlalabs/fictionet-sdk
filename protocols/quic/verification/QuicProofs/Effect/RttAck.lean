module

public import QuicProofs.Effect.RttProofs
import all FictionetProtoQuic.Groups.rtt_Newly
import all FictionetProtoQuic.Groups.rtt_Quic_receive
import all FictionetProtoQuic.Groups.rtt_Quic_sample_update
import all FictionetProtoQuic.Groups.rtt_sample

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_core QuicRttProofs

namespace QuicRttAck

def packetRows (rows : List (Option (U64 × fictionet_proto_quic.rtt.Packet))) : List RttSpec.Quic.Packet :=
  rows.filterMap fun row => row.map (fun entry => packet entry.1 entry.2)

/-- The spec's `delayedForKeys` a translated `Keys` stands for. -/
def keysView : fictionet_proto_quic.rtt.Keys → Bool
  | .Available => false
  | .Awaited => true

/-- The spec's `confirmed` a translated `Confirmation` stands for. -/
def confirmationView : fictionet_proto_quic.rtt.Confirmation → Bool
  | .Unconfirmed => false
  | .Confirmed => true

/-- The spec's `client` a translated `Role` stands for. -/
def clientView : fictionet_proto_quic.rtt.Role → Bool
  | .Client => true
  | .Server => false

/-- The spec's `peerValidated` a translated `PeerValidation` stands for. -/
def peerValidationView : fictionet_proto_quic.rtt.PeerValidation → Bool
  | .Pending => false
  | .Complete => true

def observation {N : Usize} (ack : fictionet_proto_quic.rtt.Ack N) : RttSpec.Quic.Ack :=
  { space := space ack.space
    path := ack.path.val
    largest := ack.largest.val
    newly := packetRows ack.newly.rows.val
    receivedAt := ack.received_at.val
    processedAt := ack.processed_at.val
    delayedForKeys := keysView ack.keys
    confirmed := confirmationView ack.confirmation
    delay := ack.delay.val
    maxAckDelay := ack.max_ack_delay.val
    client := clientView ack.role
    peerValidated := peerValidationView ack.peer_validation }

def timing (top : fictionet_proto_quic.rtt.Top) : Nat × Nat × Nat := (top.number.val, top.path.val, top.sent_at.val)

def stats (summary : fictionet_proto_quic.rtt.Acknowledged) : Bool × Option (Nat × Nat × Nat) :=
  (summary.eliciting, summary.top.map timing)

def foldStep (acc : fictionet_proto_quic.rtt.Acknowledged) (key : U64) (record : fictionet_proto_quic.rtt.Packet) :
    fictionet_proto_quic.rtt.Acknowledged :=
  match acc.top with
  | some top =>
    if key.val ≤ top.number.val then
      fictionet_proto_quic.rtt.Acknowledged.mk (acc.eliciting || record.eliciting) acc.top
    else
      fictionet_proto_quic.rtt.Acknowledged.mk (acc.eliciting || record.eliciting)
        (some (fictionet_proto_quic.rtt.Top.mk key record.path record.sent_at))
  | none =>
    fictionet_proto_quic.rtt.Acknowledged.mk (acc.eliciting || record.eliciting)
      (some (fictionet_proto_quic.rtt.Top.mk key record.path record.sent_at))

theorem newly_row_spec (context : fictionet_proto_quic.rtt.Newly) (acc : fictionet_proto_quic.rtt.Acknowledged) (key : U64)
    (record : fictionet_proto_quic.rtt.Packet) :
    fictionet_proto_quic.rtt.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged.row context acc key record =
      ok (foldStep acc key record) := by
  unfold fictionet_proto_quic.rtt.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged.row foldStep
  cases acc.top with
  | none => rfl
  | some top =>
    by_cases below : key.val ≤ top.number.val
    · have native : key ≤ top.number := by scalar_tac
      simp only [native, below, ↓reduceIte]
    · have native : ¬key ≤ top.number := by scalar_tac
      simp only [native, below, ↓reduceIte]

private theorem step_stats (acc : fictionet_proto_quic.rtt.Acknowledged) (key : U64) (record : fictionet_proto_quic.rtt.Packet) :
    stats (foldStep acc key record) = QuicRttFacts.statsStep (stats acc) (packet key record) := by
  obtain ⟨eliciting, top⟩ := acc
  cases top with
  | none => rfl
  | some kept =>
    simp only [foldStep, stats, QuicRttFacts.statsStep, Option.map_some, timing,
      QuicRttFacts.timing, packet]
    by_cases below : key.val ≤ kept.number.val <;> simp [below, timing]

private theorem fold_rows (rows : List (Option (U64 × fictionet_proto_quic.rtt.Packet))) (acc : fictionet_proto_quic.rtt.Acknowledged) :
    stats (rows.foldl (TableProofs.foldRow foldStep) acc) =
      (packetRows rows).foldl QuicRttFacts.statsStep (stats acc) := by
  induction rows generalizing acc with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | none => simpa [TableProofs.foldRow, packetRows] using ih acc
    | some entry =>
      simpa [TableProofs.foldRow, packetRows, step_stats] using ih (foldStep acc entry.1 entry.2)

theorem stats_spec {N : Usize} (ack : fictionet_proto_quic.rtt.Ack N) :
    table.Table.fold fictionet_proto_quic.rtt.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged
      ack.newly () (fictionet_proto_quic.rtt.Acknowledged.mk false none) ⦃ result =>
        stats result = ((observation ack).newly.any (·.eliciting),
          ((observation ack).newly.foldl QuicRttFacts.highestStep none).map QuicRttFacts.timing) ⦄ := by
  have pure : TableProofs.PureFold
      fictionet_proto_quic.rtt.Newly.Insts.Fictionet_coreTableFoldU64PacketAcknowledged () foldStep := by
    intro acc key record
    exact newly_row_spec () acc key record
  rw [TableProofs.fold_spec _ _ _ _ pure]
  simp only [spec_ok]
  rw [fold_rows ack.newly.rows.val (fictionet_proto_quic.rtt.Acknowledged.mk false none)]
  have start : stats (fictionet_proto_quic.rtt.Acknowledged.mk false none) =
      (false, (none : Option RttSpec.Quic.Packet).map QuicRttFacts.timing) := rfl
  rw [start, QuicRttFacts.stats_fold]
  simp only [Bool.false_or]
  rfl

theorem sample_spec {N : Usize} (ack : fictionet_proto_quic.rtt.Ack N) (acknowledged : fictionet_proto_quic.rtt.Acknowledged)
    (computed : stats acknowledged = ((observation ack).newly.any (·.eliciting),
      ((observation ack).newly.foldl QuicRttFacts.highestStep none).map QuicRttFacts.timing)) :
    fictionet_proto_quic.rtt.sample ack acknowledged ⦃ result =>
      result.map (·.val) = RttSpec.Quic.sample (observation ack) ⦄ := by
  rw [QuicRttFacts.sample_form]
  simp only [stats, Prod.mk.injEq] at computed
  obtain ⟨eliciting, top⟩ := computed
  rw [← eliciting, ← top]
  clear eliciting top
  unfold fictionet_proto_quic.rtt.sample
  simp only [observation]
  split
  · have late : ack.received_at.val > ack.processed_at.val := by scalar_tac
    simp only [late, ↓reduceIte, spec_ok, Option.map_none]
  · have chronology : ¬ack.received_at.val > ack.processed_at.val := by scalar_tac
    simp only [chronology, ↓reduceIte]
    cases acknowledged.eliciting with
    | false => simp [spec_ok]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases acknowledged.top with
      | none => simp [spec_ok]
      | some found =>
        simp only [Option.map_some, timing]
        have confirmationCases :
            ack.confirmation = .Unconfirmed ∨ ack.confirmation = .Confirmed := by
          cases ack.confirmation <;> simp
        have keysCases : ack.keys = .Available ∨ ack.keys = .Awaited := by
          cases ack.keys <;> simp
        rcases confirmationCases with hconfirmation | hconfirmation <;>
          rcases keysCases with hkeys | hkeys
        all_goals
          simp only [hconfirmation, hkeys, confirmationView, keysView, Bool.not_false,
            Bool.not_true, Bool.false_and, Bool.and_self, Bool.and_false]
          step* by scalar_tac
        all_goals simp_all [UScalar.eq_equiv]

theorem sample_update_spec (before : fictionet_proto_quic.rtt.Quic) (policies : fictionet_proto_quic.rtt.Choice)
    (numberSpace : fictionet_proto_quic.rtt.Space) (confirmed : Bool) (measured : Option U64)
    (delay : U128) (maximum : U64) :
    fictionet_proto_quic.rtt.Quic.sample_update before policies numberSpace confirmed measured delay maximum ⦃ result =>
      state result = match measured with
        | none => state before
        | some value => RttSpec.Quic.update (state before) (choice policies)
          (space numberSpace) confirmed value.val delay.val maximum.val ⦄ := by
  cases measured with
  | none => simp [fictionet_proto_quic.rtt.Quic.sample_update, spec_ok]
  | some value =>
    simpa [fictionet_proto_quic.rtt.Quic.sample_update] using
      update_spec before policies numberSpace confirmed value delay maximum

theorem receive_spec {N : Usize} (before : fictionet_proto_quic.rtt.Quic)
    (policies : fictionet_proto_quic.rtt.Choice) (ack : fictionet_proto_quic.rtt.Ack N) :
    fictionet_proto_quic.rtt.Quic.receive before policies ack ⦃ result =>
      state result = RttSpec.Quic.receive (state before) (choice policies) (observation ack) ⦄ := by
  obtain ⟨summary, hf, hfv⟩ := TableProofs.ok_of_spec (stats_spec ack)
  obtain ⟨measured, hm, hmv⟩ := TableProofs.ok_of_spec (sample_spec ack summary hfv)
  obtain ⟨next, hn, hnv⟩ := TableProofs.ok_of_spec
    (sample_update_spec before policies ack.space (confirmationView ack.confirmation) measured
      ack.delay ack.max_ack_delay)
  have anyNew : summary.top.isSome = !(RttSpec.Quic.newlyAcknowledged (observation ack)).isEmpty := by
    have h := congrArg (fun s => s.2.isSome) hfv
    simp only [stats, Option.isSome_map] at h
    rw [h, QuicRttFacts.highest_isSome]
    rfl
  unfold fictionet_proto_quic.rtt.Quic.receive
  rw [hf]
  simp only [bind_ok]
  unfold RttSpec.Quic.receive
  rw [← hmv, QuicRttFacts.count_form, ← anyNew]
  simp only [observation]
  clear hf hfv hmv anyNew
  cases hconfirmation : ack.confirmation <;>
    simp only [hconfirmation, confirmationView] at hn hnv ⊢
  all_goals
    rw [hm]
    simp only [bind_ok]
    rw [hn]
    simp only [bind_ok]
    clear hm hn
    cases measured with
    | none =>
      simp only [Option.map_none] at hnv ⊢
      rw [← hnv]
      have roleCases : ack.role = .Client ∨ ack.role = .Server := by
        cases ack.role <;> simp
      have peerCases : ack.peer_validation = .Pending ∨ ack.peer_validation = .Complete := by
        cases ack.peer_validation <;> simp
      rcases roleCases with hrole | hrole <;> rcases peerCases with hpeer | hpeer <;>
        cases hany : summary.top <;>
        simp_all [spec_ok, state, core.option.Option.is_some, clientView, peerValidationView]
    | some value =>
      simp only [Option.map_some]
      dsimp only at hnv
      have sameCount : next.count.val = before.count.val := by
        have hc := congrArg RttSpec.Quic.State.count hnv
        simpa only [state, QuicRttFacts.update_count] using hc
      rw [← hnv]
      clear hnv
      have roleCases : ack.role = .Client ∨ ack.role = .Server := by
        cases ack.role <;> simp
      have peerCases : ack.peer_validation = .Pending ∨ ack.peer_validation = .Complete := by
        cases ack.peer_validation <;> simp
      rcases roleCases with hrole | hrole <;> rcases peerCases with hpeer | hpeer <;>
        cases hany : summary.top <;>
        simp_all [spec_ok, state, core.option.Option.is_some, clientView, peerValidationView]

theorem observation_representable {N : Usize} (ack : fictionet_proto_quic.rtt.Ack N) :
    (observation ack).Representable := by
  have newlyLength : (packetRows ack.newly.rows.val).length < RttSpec.bufferLimit := by
    have lengthBound : (packetRows ack.newly.rows.val).length ≤ ack.newly.rows.val.length :=
      List.length_filterMap_le _ _
    have capacity : N.val < RttSpec.bufferLimit := by
      simpa only [RttSpec.bufferLimit, UScalarTy.Usize_numBits_eq] using N.hBounds
    rw [TableProofs.rows_length] at lengthBound
    omega
  have newlyFits : ∀ record ∈ packetRows ack.newly.rows.val,
      record.number < RttSpec.clockLimit ∧ record.path < RttSpec.clockLimit ∧
      record.sentAt < RttSpec.clockLimit := by
    intro record member
    obtain ⟨row, _, hr⟩ := List.mem_filterMap.mp member
    cases row with
    | none => simp at hr
    | some entry =>
      have value : packet entry.1 entry.2 = record := by simpa using hr
      rw [← value]
      exact ⟨entry.1.hBounds, entry.2.path.hBounds, entry.2.sent_at.hBounds⟩
  simp only [RttSpec.Quic.Ack.Representable, observation]
  refine ⟨ack.path.hBounds, ack.largest.hBounds, ack.received_at.hBounds, ?_⟩
  refine ⟨ack.processed_at.hBounds, ack.delay.hBounds, ack.max_ack_delay.hBounds, ?_⟩
  exact ⟨newlyLength, newlyFits⟩

/-- Boundedness of all five QUIC RTT state transitions. -/
structure QuicBounds (cfg : fictionet_proto_quic.rtt.Config) : Prop where
  initial : fictionet_proto_quic.rtt.Quic.new cfg ⦃ result => (state result).Bounded ⦄
  receive : ∀ {N : Usize} before policies (ack : fictionet_proto_quic.rtt.Ack N), (state before).Bounded →
    fictionet_proto_quic.rtt.Quic.receive before policies ack ⦃ result => (state result).Bounded ⦄
  refresh : ∀ before newest, (state before).Bounded →
    fictionet_proto_quic.rtt.Quic.refresh_minimum before newest ⦃ result => (state result).Bounded ⦄
  expire : ∀ before, (state before).Bounded →
    fictionet_proto_quic.rtt.Quic.expire before ⦃ result => (state result).Bounded ⦄
  discard : ∀ before, (state before).Bounded →
    fictionet_proto_quic.rtt.Quic.discard_keys before ⦃ result => (state result).Bounded ⦄

theorem quic_bounds (cfg : fictionet_proto_quic.rtt.Config) : QuicBounds cfg := by
  refine QuicBounds.mk ?_ ?_ ?_ ?_ ?_
  · obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (initial_spec cfg)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.Quic.initial_bounded (config cfg) cfg.initial_rtt.hBounds
  · intro N before policies ack bounded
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
  · intro before bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (discard_spec before)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.Quic.discard_bounded (state before) bounded

#print axioms stats_spec
#print axioms sample_spec
#print axioms receive_spec
#print axioms quic_bounds

end QuicRttAck
