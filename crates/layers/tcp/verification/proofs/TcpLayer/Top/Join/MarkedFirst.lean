import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Lemmas.Queue.NoneMarked
import TcpLayer.Lemmas.Queue.WaitsAfterWalk
import TcpLayer.Lemmas.Timers.ColdWalk.Run
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Top.Join.OpeningWaits
import TcpLayer.Top.Join.ResolutionOffer

/-! # A connection's segment goes after the marked replies between its two sockets

`choose_len` passes over a row that waits for a marked reply (`Tcp::row_waits`) while a reply may go, and asks every row only
when all replies in the queue wait. A reset that it moves to the queue has no mark. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (NoneMarked chosenOwed)
open TcpLayerTopInv TcpLayerQueue

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s next : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row : conn.Conn Bf Rn}

/-- `SameHolder`, and a row leaves TIME-WAIT only as it closes. -/
private abbrev HeldInTimeWait (old row : conn.Conn Bf Rn) : Prop :=
  SameHolder old row ∧ (old.state = .TimeWait → row.state = .TimeWait ∨ row.state = .Closed)

private theorem steps_in_time_wait {t : U64} : PrepareSteps mem t HeldInTimeWait where
  refl _ row := ⟨.refl row, .inl⟩
  trans first second := ⟨first.1.trans second.1, fun waits => (first.2 waits).elim second.2 (.inr ∘ second.1.closed)⟩
  planned owes run := ⟨PrepareSteps.holders.planned owes run, .inl ∘ (TcpEffect.plan_row_state run).trans⟩
  reset row owes kept := ⟨PrepareSteps.holders.reset (mem := mem) (t := t) row owes kept, .inl⟩
  walked marked row := ⟨PrepareSteps.holders.walked (mem := mem) (t := t) marked row, fun waits =>
    .inl ((TcpLayerTopTimersDeferred.walkRow_state marked row).trans waits)⟩
  ticked runs due run := by
    have held := PrepareSteps.holders.ticked runs due run
    refine ⟨held, fun waits => ?_⟩
    rcases TcpEffect.tick_ends run with ⟨same, -⟩ | closed | listens
    · exact .inl (same.trans waits)
    · exact .inr closed
    · rcases held.forward (by simp [TcpEffect.Synchronized, waits]) with closed | ⟨past, -⟩
      · exact .inr closed
      · exact absurd listens past.2.1

/-- The walk over the rows, while a reply may go. -/
private theorem none_marked_of_walk {eff : U64} {len : Usize} (ring : OwedRing (owedLaw laws) s)
    (run : Tcp.choose_rows_cold mem s eff true = ok (some (at_, len), next)) (slot : SlotSome mem next at_ row)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) :
    NoneMarked (owedLaw laws) (· = row.ends) (chosenOwed s).val next := by
  obtain ⟨count, counted, -⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, loop⟩ := TcpLayerColdWalk.of_run counted run
  obtain ⟨-, answered⟩ := TcpLayerColdWalk.keeps mem (fun t => OwedRing (owedLaw laws) t ∧
      chosenOwed t = chosenOwed s) eff true count
    (fun _ _ _ _ held offer => ⟨offer_keeps (queue_owed_only _) _ _ _ _ _ held.1 offer,
      (TcpLayerColdWalk.offer_frame mem _ _ _ _ _ offer).chosen.trans held.2⟩)
    (fun _ held => ⟨⟨held.1.start_lt, held.1.len_le⟩, held.2⟩) _ _ _ _ _ _ le_rfl ⟨ring, rfl⟩ loop
  obtain ⟨chosen, _, _, -, -, offer, round, ⟨ring, first⟩, waits, start⟩ := answered _ _ rfl
  obtain ⟨-, -, reset | ⟨here, -⟩⟩ := TcpLayerTopTimersProgress.offer_some_facts mem laws.rows _ _ _ _ _ offer
  · cases chosen.symm.trans reset
  cases chosen.symm.trans here
  have kept {P : Tcp M Bf Rn Rw Ow → Prop} (offers : ∀ {t t' o}, P t → Tcp.offer mem t at_ eff = ok (o, t') → P t')
      (clear : ∀ {t}, P t → P { t with prepared := .Nothing }) (held : P round) : P next := by
    rcases start with rfl | ⟨_, _, before, rfl⟩
    · exact offers held offer
    · exact offers (clear (offers held before)) offer
  have rows := kept (P := RowsRel mem (fun _ => HeldInTimeWait) round) (steps_in_time_wait.offer (laws := laws) · ·)
    ((steps_in_time_wait (mem := mem) (t := eff)).rows · rfl) (.of_rows (steps_in_time_wait (mem := mem) (t := eff)).refl rfl)
  obtain ⟨old, prior, held, waits_⟩ := rows.back at_ row slot
  have same := (Continues.of_held held.toHeldAs held.pair four).resolve_right id
  obtain ⟨_, asked, none_⟩ := TcpEffect.Tcp.row_waits_spec laws.rows ring at_
  rw [same.ends, ← first]
  exact kept (offer_keeps noneMarked_owed_only _ _ _ _ _ · ·) (noneMarked_owed_only.frame _ _ · rfl rfl rfl rfl)
    (none_ old prior.choose_spec.2.2 (fun was => (waits_ was).elim open_ fun closed => by rw [closed] at four; exact four)
      (Library.ok_inj (asked.symm.trans (waits rfl))))

/-- **When `choose_len` offers a connection's segment, no reply between its two sockets that may go is marked.** -/
theorem marked_first (ring : OwedRing (owedLaw laws) s) {now : U64} {o : Option Usize}
    (run : Tcp.choose_len mem s now = ok (o, next)) (offers : next.prepared = .Row at_) (slot : SlotSome mem next at_ row)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) :
    NoneMarked (owedLaw laws) (· = row.ends) (chosenOwed next).val next := by
  by_cases empty : s.owed_len.val = 0
  · have none_ := choose_len_keeps noneMarked_owed_only s now o next
      (⟨ring, fun _ _ _ inside => absurd inside (by omega)⟩ : NoneMarked (owedLaw laws) (fun _ => True) 0 s) run
    exact ⟨none_.ring, fun _ _ _ inside at_ _ => none_.unmarked (Nat.zero_le _) inside at_ trivial⟩
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok, ite_eq_left (by simp; scalar_tac)] at run
  obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, clear, run⟩ := Library.bind_ok_inv run
  have kept := step_clock_keeps placesKept_owed_only clock (⟨ring, le_rfl, fun _ _ => rfl⟩ : PlacesKept (owedLaw laws) s s)
  replace kept : PlacesKept (owedLaw laws) s mid := by
    split at clear
    · exact maybe_clear_deferred_keeps placesKept_owed_only _ _ _ kept clear
    · exact Library.ok_inj clear ▸ kept
  rw [ite_eq_left (by have := kept.len; scalar_tac)] at run
  have ends {waiting walked : Tcp M Bf Rn Rw Ow} {eff reply row_}
      (walk : Tcp.choose_rows_cold mem waiting eff reply = ok (row_, walked))
      (none_ : NoneMarked (owedLaw laws) (· = row.ends) (chosenOwed waiting).val walked) :
      NoneMarked (owedLaw laws) (· = row.ends) (chosenOwed walked).val { walked with prepared := .Row at_ } :=
    (TcpLayerColdWalk.frame_of_run walk).chosen ▸ noneMarked_owed_only.frame _ _ none_ rfl rfl rfl rfl
  cases TcpEffect.Tcp.chooseOwing_run run with
  | reply asked => cases asked; cases offers
  | after _ _ again => cases again <;> cases offers
  | row asked walk =>
    cases offers
    have marks := ends walk
    refine marks ?_
    cases asked with
    | chosen => exact none_marked_of_walk ⟨kept.ring.start_lt, kept.ring.len_le⟩ walk slot four open_
    | wait _ all =>
      refine (choose_rows_cold_keeps (P := NoneMarked (owedLaw laws) (fun _ => True) _) noneMarked_owed_only _ _ _ _ _ ?_ walk).imp
        fun _ _ => trivial
      exact ⟨⟨kept.ring.start_lt, kept.ring.len_le⟩, fun _ _ late inside => absurd (late.trans_lt inside) all⟩

end TcpLayerTopJoin
