import TcpLayer.Inv.TopInv.RowDefs.TimerStart
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs

/-! # An arrival's round-trip sample comes before the losses it finds -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTopInv
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

/-- The entry that set off what ends a log is no earlier than any entry that is not set off. -/
theorem lastTrigger_after {before : List (Entry Msg)} {d : Entry Msg} (own : d.isReaction = false)
    (after : List (Entry Msg)) {j : Nat} {e : Entry Msg}
    (last : lastTrigger (before ++ d :: after) = some (j, e)) : e ∈ d :: after := by
  induction after using List.reverseRecOn with
  | nil =>
    rw [lastTrigger_of_getLast (List.getLast?_concat (l := before) (a := d)) own] at last
    simp only [Option.some.injEq, Prod.mk.injEq] at last
    exact last.2 ▸ List.mem_cons_self
  | append_singleton after f ih =>
    have split : before ++ d :: (after ++ [f]) = (before ++ d :: after) ++ [f] := by simp
    rw [split] at last
    cases reads : f.isReaction with
    | true =>
      rw [lastTrigger_snoc_reaction _ _ reads] at last
      exact List.mem_append_left [f] (ih last)
    | false =>
      rw [lastTrigger_of_getLast (List.getLast?_concat (l := before ++ d :: after) (a := f)) reads] at last
      simp only [Option.some.injEq, Prod.mk.injEq] at last
      exact last.2 ▸ List.mem_append_right (d :: after) (List.mem_singleton.mpr rfl)

/-- What an arrival sets off has no sample after a loss it finds (`RttSamplesOk`). -/
theorem no_sample_after_loss {a : Agreed} {before es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (samples : RttSamplesOk a (before ++ .received x m :: es)) (reacts : ∀ e ∈ es, ReactEntry e) :
    ∀ e ∈ es.dropWhile Entry.isReaction, e.isRtt = false := by
  intro e member
  cases reads : e.isRtt with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨t, r, rfl⟩ : ∃ t r, e = .rtt t r := by cases e <;> first | exact ⟨_, _, rfl⟩ | cases reads
    obtain ⟨early, late, parts⟩ := List.append_of_mem member
    have whole := List.takeWhile_append_dropWhile (p := Entry.isReaction) (l := es)
    rw [parts] at whole
    cases early with
    | nil =>
      have := List.head?_dropWhile_not Entry.isReaction es
      rw [parts] at this
      simp [Entry.isReaction] at this
    | cons d early =>
      have own : d.isReaction = false := by
        have := List.head?_dropWhile_not Entry.isReaction es
        rw [parts] at this
        simpa using this
      have log : before ++ .received x m :: es =
          ((before ++ .received x m :: es.takeWhile Entry.isReaction) ++ d :: early) ++
            Entry.rtt t r :: late := by
        conv_lhs => rw [← whole]
        simp
      rw [log] at samples
      obtain ⟨j, y, n, -, last, -⟩ := samples _ t r (List.getElem?_append_right (le_refl _) |>.trans (by simp))
      rw [List.take_left] at last
      have inside := lastTrigger_after own early last
      have here : Entry.received y n ∈ es := by
        rw [← whole]
        refine List.mem_append_right _ ?_
        exact List.mem_append_left _ inside
      rcases reacts _ here with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

open TcpLayerRtoWhole TcpLayerTimerStart in
/-- What an arrival sets off, but a sample, does not move the timeout. -/
theorem rtoAfter_react {p : RtoProfile} {a : Agreed} {e : Entry Msg} (react : ReactEntry e)
    (noSample : e.isRtt = false) (tr : List (Entry Msg)) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  rcases react with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨t, y, rfl⟩
  · cases noSample
  · exact rtoAfter_reaction rfl rfl tr
  · exact rtoAfter_reaction rfl rfl tr
  · exact rtoAfter_reaction rfl rfl tr
  · have same : proj (tr ++ [.lossDetected t y]) = proj tr := by
      simp [proj, Entry.event?, List.filterMap_append]
    rw [rtoAfter_snoc]
    unfold rtoStep
    dsimp only
    rw [same]
    simp

/-- The timeout after an arrival is the one after what it set off next. -/
theorem rtoAfter_arrival {p : RtoProfile} {a : Agreed} {before es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (samples : RttSamplesOk a (before ++ .received x m :: es)) (reacts : ∀ e ∈ es, ReactEntry e) :
    rtoAfter p a (before ++ .received x m :: es) =
      rtoAfter p a (before ++ .received x m :: es.takeWhile Entry.isReaction) := by
  have late := no_sample_after_loss samples reacts
  have go (rest : List (Entry Msg)) (all : ∀ e ∈ rest, ReactEntry e ∧ e.isRtt = false)
      (tr : List (Entry Msg)) : rtoAfter p a (tr ++ rest) = rtoAfter p a tr := by
    induction rest using List.reverseRecOn with
    | nil => rw [List.append_nil]
    | append_singleton rest e ih =>
      obtain ⟨react, noSample⟩ := all e (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rw [← List.append_assoc, rtoAfter_react react noSample,
        ih fun e member => all e (List.mem_append_left _ member)]
  have parts : before ++ .received x m :: es =
      (before ++ .received x m :: es.takeWhile Entry.isReaction) ++ es.dropWhile Entry.isReaction := by
    simp [List.takeWhile_append_dropWhile]
  rw [parts]
  exact go _ (fun e member =>
    ⟨reacts e ((List.dropWhile_suffix _).subset member), late e member⟩) _

end TcpLayerTopOpenGoRowRecords
