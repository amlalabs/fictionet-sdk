import TcpLayerTopDataRfcHostRx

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

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcReact

variable {Message : Type}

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

private theorem incAt_append_last_tail_react (init : List (Inc Message)) (last : Inc Message)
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

private theorem mem_of_mem_subLog_react {n : Nat} {x : Tagged Message} {l : List (HostEv Message)}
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

theorem hostReads_snoc_conn_nonWireReact {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ e.time)
    (hlast_ok : ({ last with own := last.own ++ [.entry e] } : Inc Message).Ok cfgOf secret tolPpm cfg)
    (hno_listen : nextStart last.toConn ≠ .listen) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  intro ev cs'
  rcases hreads with ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, hlistUniq, htoListen, hpw⟩
  have hno : (Ev.entry e).isOpen = false := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hsub_len : (subLog nm log).length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hrec_nm.2.2.2.2.2.1
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  have hsub_le : ∀ i, i ≤ log.length → (subLog nm (log.take i)).length ≤ (subLog nm log).length := by
    intro i hi
    have hsplit : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
    conv_rhs => rw [hsplit, subLog_append, List.length_append]
    omega
  have hrecAt_le : ∀ i n, i ≤ log.length →
      recordAt cs' ((log ++ [ev]).take i) n = recordAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      exact stateOf_append_last_snoc_le init last (.entry e) (subLog n (log.take i)).length
        (awaitsAt n (log.take i)) (by have := hsub_le i hi; omega)
    · simp only [cs', hn, ↓reduceIte]
  have htsAt_le : ∀ i n, i ≤ log.length →
      tsForNewAt cs' ((log ++ [ev]).take i) n = tsForNewAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      have hcur := current_append_last_snoc_le init last (.entry e) (subLog n (log.take i)).length
        (by have := hsub_le i hi; omega)
      dsimp only at hcur
      cases h1 : current (init ++ [{ last with own := last.own ++ [.entry e] }])
          (subLog n (log.take i)).length with
      | none =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rfl
        | some q => rw [h1, h2] at hcur; simp at hcur
      | some p =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rw [h1, h2] at hcur; simp at hcur
        | some q =>
          rw [h1, h2] at hcur
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨-, ha, hPrefix⟩ := hcur
          change timestampOfferNow p.1.agreed (entries p.2) =
            timestampOfferNow q.1.agreed (entries q.2)
          rw [ha, hPrefix]
    · simp only [cs', hn, ↓reduceIte]
  have hrecAt_end : ∀ n, recordAt cs' (log ++ [ev]) n = recordAt cs log n := by
    intro n
    unfold recordAt
    rw [awaitsAt_snoc_nonOpen n nm log ⟨none, none, .entry e⟩ hno]
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm, subLog_append]
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len]
      exact stateOf_append_last_snoc_nonWireReact_end init last e he (awaitsAt n log)
    · simp only [cs', hn, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm hn
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
  have hheld_le : ∀ i, i ≤ log.length → held cs' ((log ++ [ev]).take i) = held cs (log.take i) := by
    intro i hi
    unfold held
    have htk : (log ++ [ev]).take i = log.take i := take_snoc_of_le hi
    have hrec_eq : ∀ n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n := fun n => by
      have h := hrecAt_le i n hi
      rwa [htk] at h
    rw [htk]
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [names_append] at hn
    simp only [ev, names, List.mem_append, List.mem_singleton] at hn
    by_cases heq : n = nm
    · subst heq
      simp only [cs', ↓reduceIte]
      rw [subLog_append]
      simp only [ev, subLog, ↓reduceIte]
      refine recReads_snoc_last_nonWireReact he hrec_nm ?_ hlast_ok
      intro x hx tx htx
      exact htime (.conn n x) (mem_of_mem_subLog_react hx) tx htx
    · have hn_log : n ∈ names log := by rcases hn with h | h; exact h; exact absurd h heq
      simp only [cs', heq, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm heq
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
      exact hrecs n hn_log
  · intro i e0 hi
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      have h0 := hevok i e0 hi
      have hh : held cs' ((log ++ [ev]).take i) = held cs (log.take i) := hheld_le i (Nat.le_of_lt hlt)
      have hholds : ∀ n w, Holds cs' ((log ++ [ev]).take i) n w ↔ Holds cs (log.take i) n w := by
        intro n w; cases w <;> simp [Holds, hrecAt_le i n (Nat.le_of_lt hlt)]
      cases e0 with
      | conn n x =>
        simp only [EvOk] at h0 ⊢
        cases hx : x.ev with
        | entry en =>
          cases en with
          | received r m =>
            cases hp : x.pair with
            | none => simp only [hx, hp]
            | some p =>
              simp only [hx, hp] at h0 ⊢
              obtain ⟨w, hd, hho, hl⟩ := h0
              exact ⟨w, by rw [hh]; exact hd, (hholds n w).mpr hho,
                by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
          | icmp t ic =>
            simp only [hx] at h0 ⊢
            obtain ⟨p, h1, h2, hho, h3⟩ := h0
            exact ⟨p, h1, h2, (hholds n (.tcb p)).mpr hho, h3⟩
          | _ => simp only [hx]
        | dropped t s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
        | reset t s err =>
          cases hp : x.pair with
          | none => simp only [hx, hp]
          | some p =>
            simp only [hx, hp] at h0 ⊢
            exact (hholds n (.tcb p)).mpr h0
      | closed t a rep =>
        simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | listen t n a rep =>
        simp only [EvOk] at h0 ⊢
        obtain ⟨ha, hb, hc, l, hd, hho, hl⟩ := h0
        exact ⟨ha, hb, hc, l, by rw [hh]; exact hd, (hholds n (.listen l)).mpr hho,
          by rw [htsAt_le i n (Nat.le_of_lt hlt)]; exact hl⟩
      | ignored t a =>
        simp only [EvOk] at h0 ⊢; rw [hh]; exact h0
      | discarded t src dst s err => exact h0
      | refused t l la why => exact h0
    · by_cases heq : i = log.length
      · subst heq; simp at hi; subst hi
        rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n x hi hpass j hji x' hj
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      exact hopen1 i n x hi hpass j hji x' hj
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        obtain ⟨t, la, h0⟩ := hpass
        rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h0
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i t l la hi
    have hlt : i < log.length := by
      by_contra hge
      by_cases heq : i = log.length
      · subst heq; simp at hi
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    obtain ⟨n, hn, c, evs, hcur, hend, hp1, hp2, hdisj⟩ := hopen2 i t l la hi
    by_cases heqn : n = nm
    · subst heqn
      have hcur_eq := current_append_last_snoc_le init last (.entry e)
        (subLog n (log.take i)).length (by have := hsub_le i (Nat.le_of_lt hlt); omega)
      dsimp only at hcur_eq
      rw [hcs_nm] at hcur
      rw [hcur] at hcur_eq
      cases hcur' : current (init ++ [{ last with own := last.own ++ [.entry e] }]) (subLog n (log.take i)).length with
      | none => rw [hcur'] at hcur_eq; simp at hcur_eq
      | some p =>
        rw [hcur'] at hcur_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur_eq
        rcases hcur_eq with ⟨hp_eq, ha_eq, hevs_eq⟩
        refine ⟨n, hn, p.1, p.2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [cs', ↓reduceIte]; exact hcur'
        · rw [hevs_eq]; exact hend
        · rw [ha_eq, hevs_eq]; exact hp1
        · rw [ha_eq, hevs_eq]; exact hp2
        · rw [ha_eq, hevs_eq, hp_eq]; exact hdisj
    · exact ⟨n, hn, c, evs, by simp only [cs', heqn, ↓reduceIte]; exact hcur, hend, hp1, hp2, hdisj⟩
  · intro i n1 n2 p hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact huniq i n1 n2 p hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : p ∈ (recordAt cs (log.take log.length) n1).tcbs := by simpa [List.take_length] using h1
      have h2' : p ∈ (recordAt cs (log.take log.length) n2).tcbs := by simpa [List.take_length] using h2
      exact huniq log.length n1 n2 p hne h1' h2'
  · intro i n x t l b r p hi hx hp n' hne
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [hrecAt_le i n' (Nat.le_of_lt hlt)]
      apply hact i n x t l b r p hi hx _ n' hne
      rcases hp with hp | ⟨c, hinc, hcp⟩
      · exact Or.inl hp
      · rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinc
        by_cases heqn : n = nm
        · subst heqn
          simp only [cs', ↓reduceIte] at hinc
          have hsub_lt : (subLog n (log.take i)).length < (subLog n log).length := by
            have hsplit : log = log.take i ++ log[i]'(hlt) :: log.drop (i + 1) := by
              conv_lhs => rw [← List.take_append_drop i log]
              congr 1
              exact (List.getElem_cons_drop hlt).symm
            have hhi : log[i]'(hlt) = HostEv.conn n x := by
              have := List.getElem?_eq_getElem hlt; rw [hi] at this; exact (Option.some.inj this).symm
            conv_rhs => rw [hsplit, hhi, subLog_append]
            simp [subLog]
          have hinc_eq := incAt_append_last_snoc init last (.entry e)
            (subLog n (log.take i)).length (by omega)
          rw [hinc] at hinc_eq
          cases hinc0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
          | none => rw [hinc0] at hinc_eq; simp at hinc_eq
          | some c0 =>
            rw [hinc0] at hinc_eq
            simp only [Option.map_some, Option.some.injEq] at hinc_eq
            refine Or.inr ⟨c0, by rw [hcs_nm]; exact hinc0, ?_⟩
            by_cases hlt_i : (subLog n (log.take i)).length < (init.map fun d => d.own).flatten.length
            · simp only [hlt_i, ↓reduceIte] at hinc_eq; rw [← hinc_eq]; exact hcp
            · simp only [hlt_i, ↓reduceIte] at hinc_eq
              have hc0_eq : c0 = last := by
                have := incAt_append_last_tail_react init last (subLog n (log.take i)).length hlt_i (by omega)
                rw [this] at hinc0; exact (Option.some.inj hinc0).symm
              rw [hc0_eq]; rw [hinc_eq] at hcp; exact hcp
        · simp only [cs', heqn, ↓reduceIte] at hinc
          exact Or.inr ⟨c, hinc, hcp⟩
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hx
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge, hrecAt_end n1] at h1
      rw [List.take_of_length_le hge, hrecAt_end n2] at h2
      have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by
        simpa [List.take_length] using h1
      have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by
        simpa [List.take_length] using h2
      exact hlistUniq log.length n1 n2 aw1 aw2 hne h1' h2'
  · intro n hn idx c hget hend hns
    have hn_log : n ∈ names log := by
      rw [names_append] at hn
      simp only [ev, names, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl
      · exact h
      · exact hmem
    have hrec_n := hrecs n hn_log
    have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [ev]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [ev]) k) n aw) ↔
        (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro k hk1 hkle
      rw [hostPrefixAt_append_left n log [ev] k hk1 hkle]
      obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log k
      have hrec_m : ∀ n', recordAt cs' (log.take m) n' = recordAt cs (log.take m) n' := fun n' => by
        have h := hrecAt_le m n' hm
        rwa [take_snoc_of_le hm] at h
      rw [htk]
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
    by_cases heqn : n = nm
    · subst heqn
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (cs n)[idx]? = some c := by
          rw [hcs_nm, List.getElem?_append_left hidx]
          rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [{ last with own := last.own ++ [Ev.entry e] }]).take (idx + 1) =
            (cs n).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
          rw [foldl_own_length_eq, Nat.zero_add, hsub_len, hcs_nm,
            List.take_append_of_le_length (by omega)]
          have : ((init.take (idx + 1)).map fun x => x.own).flatten.length ≤
              (init.map fun x => x.own).flatten.length := by
            conv_rhs => rw [← List.take_append_drop (idx + 1) init]
            simp only [List.map_append, List.flatten_append, List.length_append]
            omega
          omega
        have h0 := htoListen n hn_log idx c hget_old hend hns
        have hbe := hblocked_eq _ hk1 hkle
        rw [htake_eq]
        by_cases hnext_lt : idx + 1 < init.length
        · have h1 : (init ++ [{ last with own := last.own ++ [.entry e] }])[idx + 1]? = (cs n)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs n)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [{ last with own := last.own ++ [.entry e] }])[idx + 1]? =
              some { last with own := last.own ++ [.entry e] } := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (cs n)[idx + 1]? = some last := by
            rw [hcs_nm, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          rw [h1]; rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hproto_eq : ({ last with own := last.own ++ [.entry e] } : Inc Message).toConn.proto =
            last.toConn.proto := by
          show proj (entries (last.carried ++ (last.own ++ [.entry e]))) =
            proj (entries (last.carried ++ last.own))
          rw [← List.append_assoc, entries_snoc_entry,
            proj_snoc_none _ e (isNonWireReact_event?_none he)]
        have hsame : nextStart ({ last with own := last.own ++ [.entry e] } : Inc Message).toConn =
            nextStart last.toConn := by
          unfold nextStart
          rw [hproto_eq]
        exact False.elim (hno_listen (hsame.symm.trans hns))
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
        rw [foldl_own_length_eq, Nat.zero_add]
        have hm := congrArg List.length hrec_n.2.2.2.2.2.1
        simp only [List.length_map] at hm
        rw [hm]
        conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
        simp only [List.map_append, List.flatten_append, List.length_append]
        omega
      have h0 := htoListen n hn_log idx c hget hend hns
      have hbe := hblocked_eq _ hk1 hkle
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [ev, HostEv.time, Ev.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

#print axioms reactionEnd_snoc_reaction_lt
#print axioms recReads_snoc_last_nonWireReact
#print axioms hostReads_snoc_conn_nonWireReact

end TcpLayerTopDataRfcReact
