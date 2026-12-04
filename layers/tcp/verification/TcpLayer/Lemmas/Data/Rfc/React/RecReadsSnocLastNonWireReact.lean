import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcReact

variable {Message : Type}

/-! # Frozen RFC trace and host-log snoc preservation for non-wire reaction entries

Invariant-independent lemmas on `TcpProtoSpec`, `RfcFormTcp`, and `RfcFormTcpHost`
for appending non-wire reaction entries (`.rtt t r`, `.congestion t c`, `.report t rep`)
inside an open reaction burst:
* `reactionEnd_snoc_reaction_lt`: appending an `Entry.isReaction = true` entry
  never closes an open reaction burst (`reactionEnd < length` on `tr ++ [e]`
  implies `reactionEnd` already ended strictly inside `tr`).
* `recReads_snoc_last_nonWireReact` and `hostReads_snoc_conn_nonWireReact`:
  appending `.conn nm ⟨none, none, .entry e⟩` for any `IsNonWireReactEntry e`
  preserves `RecReads` and `HostReads` with unchanged `proj`, `listens`,
  `stateOf`, `recordAt`, `held`, and `IncReopens`.
-/

/-! ## Pure `takeWhile` and `reactionEnd` lemmas for reaction entries -/

theorem takeWhile_append_of_all_false {α : Type} (p : α → Bool) (l : List α) (x : α)
    (h : (l.takeWhile p).length < l.length) :
    (l ++ [x]).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile] at h ⊢
    cases hpa : p a
    · simp [hpa]
    · simp only [hpa, List.length_cons] at h ⊢
      rw [ih (by omega)]

theorem takeWhile_append_of_all_true {α : Type} (p : α → Bool) (l : List α) (x : α)
    (hl : (l.takeWhile p).length = l.length) (hx : p x = true) :
    (l ++ [x]).takeWhile p = l ++ [x] := by
  induction l with
  | nil => simp [List.takeWhile, hx]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile] at hl ⊢
    cases hpa : p a
    · simp [hpa] at hl
    · simp only [hpa, List.length_cons] at hl ⊢
      rw [ih (by omega)]

theorem length_takeWhile_le_len {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp [List.takeWhile]
  | cons a t ih =>
    simp only [List.takeWhile, List.length_cons]
    cases p a
    · simp
    · simp only [List.length_cons]; omega

/-- Appending a reaction entry `e` (`e.isReaction = true`) never closes an open
reaction burst: if `reactionEnd (tr ++ [e]) j < (tr ++ [e]).length`, then the
burst after `j` had already ended strictly before `tr.length`, and
`reactionEnd (tr ++ [e]) j = reactionEnd tr j < tr.length`. -/
theorem reactionEnd_snoc_reaction_lt {tr : List (Entry Message)} {e : Entry Message}
    {j : Nat} (hj : j < tr.length) (hr : e.isReaction = true)
    (hre : reactionEnd (tr ++ [e]) j < (tr ++ [e]).length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j ∧ reactionEnd tr j < tr.length := by
  unfold reactionEnd at hre ⊢
  dsimp only at hre ⊢
  have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop] at hre ⊢
  have hle := length_takeWhile_le_len Entry.isReaction (tr.drop (j + 1))
  by_cases hlt : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length < (tr.drop (j + 1)).length
  · rw [takeWhile_append_of_all_false Entry.isReaction _ e hlt]
    rw [List.length_drop] at hlt
    exact ⟨rfl, by omega⟩
  · have heq : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length = (tr.drop (j + 1)).length := by omega
    rw [takeWhile_append_of_all_true Entry.isReaction _ e heq hr,
      List.length_append, List.length_singleton, List.length_drop] at hre
    simp only [List.length_append, List.length_singleton] at hre
    omega

theorem reactionEnd_snoc_reaction_of_lt {tr : List (Entry Message)} {e : Entry Message}
    {j : Nat} (hj : j < tr.length) (hre : reactionEnd tr j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  unfold reactionEnd at hre ⊢
  dsimp only at hre ⊢
  have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop]
  have hlt : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length < (tr.drop (j + 1)).length := by
    rw [List.length_drop]; omega
  rw [takeWhile_append_of_all_false Entry.isReaction _ e hlt]

/-! ## Non-wire reaction entry predicate and `RecReads`/`HostReads` snoc preservation -/

/-- Non-wire reaction entries: `.rtt`, `.congestion`, and `.report`.
All three satisfy `event? = none`, `isReaction = true`, `input = false`,
`isOpen = false`, and `addressed = false`. -/
def IsNonWireReactEntry (e : Entry Message) : Prop :=
  (∃ t r, e = .rtt t r) ∨
  (∃ t c, e = .congestion t c) ∨
  (∃ t rep, e = .report t rep)

theorem isNonWireReact_event?_none {e : Entry Message} (he : IsNonWireReactEntry e) :
    e.event? = none := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem isNonWireReact_isReaction {e : Entry Message} (he : IsNonWireReactEntry e) :
    e.isReaction = true := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem isNonWireReact_input_false {e : Entry Message} (he : IsNonWireReactEntry e) :
    e.input = false := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private theorem lastCall_snoc_nonWireReact {α : Type} (tr : List (Entry Message))
    (f : UserCall → Option α) (e : Entry Message) (he : IsNonWireReactEntry e) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem listens_snoc_nonWireReact (l : List (Ev Message)) (e : Entry Message)
    (he : IsNonWireReactEntry e) :
    listens (l ++ [.entry e]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  rw [lastCall_snoc_nonWireReact _ _ e he]

theorem incAt_append_last_tail_react (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt; simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

private theorem current_append_last_at_end_react (init : List (Inc Message)) (last : Inc Message) :
    current (init ++ [last]) ((init.map fun c => c.own).flatten.length + last.own.length) =
      some (last, last.carried ++ last.own) := by
  induction init with
  | nil => simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
      rw [hsub]
      exact ih

theorem stateOf_append_last_snoc_nonWireReact_end (init : List (Inc Message)) (last : Inc Message)
    (e : Entry Message) (he : IsNonWireReactEntry e) (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry e] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h1 := current_append_last_snoc_end init last (.entry e)
  have h2 := current_append_last_at_end_react init last
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
      proj (entries (last.carried ++ last.own)) := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isNonWireReact_event?_none he)]
  have hlis : listens (last.carried ++ (last.own ++ [.entry e])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]
    exact listens_snoc_nonWireReact (last.carried ++ last.own) e he
  have hact : activeOpen (last.carried ++ (last.own ++ [.entry e])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]
    unfold activeOpen; rw [entries_snoc_entry]; unfold lastCall
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  simp only [hproj, hlis, hact]

private theorem linked_snoc_last_react {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried)
    (hag : last'.agreed = last.agreed) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, ?_, ?_⟩, trivial⟩
      · rcases hns with hns | ⟨hl, hf⟩
        · exact Or.inl (hst.trans hns)
        · exact Or.inr ⟨hl, hst.trans hf⟩
      · rw [hst]
        cases h : last.start
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar, hag]; exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

private theorem pairsLinked_snoc_last_react {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

private theorem incReopens_snoc_last_react {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isNonWireReact_event?_none he)]
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      have := hre.1 hs net hnet
      simpa only [hproto] using this
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · have := hre.1 hs net hnet
          unfold resumedOwn at this ⊢
          simp only [List.map_cons, List.map_nil] at this ⊢
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte] at this ⊢
            rw [entries_snoc_entry, proj_snoc_none _ e (isNonWireReact_event?_none he)]
            exact this
          · simp only [hres, ↓reduceIte] at this ⊢
            exact this
        · exact ih hre.2
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        exact ⟨hre.1, ih hre.2⟩

theorem mem_of_mem_subLog_react {n : Nat} {x : Tagged Message} {l : List (HostEv Message)}
    (hx : x ∈ subLog n l) : HostEv.conn n x ∈ l := by
  induction l with
  | nil => simp [subLog] at hx
  | cons a t ih =>
    cases a with
    | conn m y =>
      simp only [subLog] at hx
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hx)
      · simp only [hmn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

theorem recReads_snoc_last_nonWireReact {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (Tagged Message)}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [last]))
    (htime : ∀ x ∈ log, ∀ tx, x.ev.time = some tx → tx ≤ e.time)
    (hlast_ok : ({ last with own := last.own ++ [.entry e] } : Inc Message).Ok cfgOf secret tolPpm cfg) :
    RecReads cfgOf secret tolPpm cfg (log ++ [⟨none, none, .entry e⟩])
      (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  rcases hrec with ⟨hfirst, hlink, hpl, hre, hlast_end, hmap, hpw, htag, hall_ok⟩
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isNonWireReact_event?_none he)]
  have hlen_log : log.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c0, rest, hcs, hf, hc⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨{ last with own := last.own ++ [.entry e] }, [], rfl, hf, hc⟩
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨a, t ++ [{ last with own := last.own ++ [.entry e] }], rfl, hf, hc⟩
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last_react hlink rfl rfl rfl
  · exact pairsLinked_snoc_last_react hpl
  · exact incReopens_snoc_last_react he hre
  · intro c hc hend
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hlast_is : (init ++ [last]).getLast? = some last := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have := hlast_end last hlast_is (by rw [← hproto]; exact hend)
    unfold nextStart at this ⊢
    simpa only [hproto] using this
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    simp only [Ev.time, Option.some.injEq] at htb; subst htb
    exact htime x hx ta hta
  · intro k x hk
    by_cases hlt : k < log.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨c, hinc, htok⟩ := htag k x hk
      have hinc' := incAt_append_last_snoc init last (.entry e) k (by omega)
      rw [hinc] at hinc'
      by_cases hlt_init : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        exact ⟨c, hinc', htok⟩
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        have hc_eq : c = last := by
          have := incAt_append_last_tail_react init last k hlt_init (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        rw [hc_eq] at htok
        exact ⟨{ last with own := last.own ++ [.entry e] }, hinc', htok⟩
    · by_cases heq : k = log.length
      · subst heq
        simp at hk; subst hk
        refine ⟨{ last with own := last.own ++ [.entry e] }, ?_, ?_⟩
        · rw [hlen_log]; exact incAt_append_last_at_end init last (.entry e)
        · refine ⟨fun _ h => (by cases h), fun h => ?_, ?_⟩
          · rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
          · unfold Fits
            refine ⟨?_, ?_⟩
            · intro _ _ _ h
              rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
            · rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
      · have : (log ++ [(⟨none, none, .entry e⟩ : Tagged Message)]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hall_ok c (List.mem_append_left _ hc)
    · simp only [List.mem_singleton] at hc; subst hc
      exact hlast_ok

#print axioms reactionEnd_snoc_reaction_lt
#print axioms recReads_snoc_last_nonWireReact
end TcpLayerTopDataRfcReact
