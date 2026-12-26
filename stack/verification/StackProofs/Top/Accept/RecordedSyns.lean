import RfcFormTcp

namespace StackAccept

open TcpProtoSpec

/-- The SYN transmissions on the connection's record. -/
def recordedSyns {Message : Type} (log : List (Ev Message)) : List Tx :=
  (txs (proj (entries log))).filter (·.seg.isSyn)

 /-- A SYN followed by no other sent SYN is the last one on the record. -/
theorem recordedSyns_last {Message : Type} {log : List (Ev Message)}
    {before after : List (Entry Message)} {x : Tx} {more : SendMore}
    (split : entries log = before ++ .sent x more :: after) (syn : x.seg.isSyn = true)
    (shape : ShapeOk after) (last : ∀ z m, .sent z m ∈ after → z.seg.isSyn = false) :
    (recordedSyns log).getLast? = some x := by
  have none : ((txs (proj after)).filter (·.seg.isSyn)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro tx member
    obtain ⟨sent, syn⟩ := List.mem_filter.mp member
    obtain ⟨ev, here, txOf⟩ := List.mem_filterMap.mp sent
    obtain ⟨entry, among, eventOf⟩ := List.mem_filterMap.mp here
    cases entry with
    | wire event =>
      simp only [Entry.event?, Option.some.injEq] at eventOf
      subst event
      cases ev with
      | sent => exact shape _ among
      | _ => simp [Event.tx?] at txOf
    | sent sent more =>
      simp only [Entry.event?, Option.some.injEq] at eventOf
      subst ev
      obtain rfl := Option.some.inj txOf
      exact Bool.false_ne_true ((last _ _ among).symm.trans syn)
    | user time call =>
      cases call <;> simp only [Entry.event?, Option.some.injEq, reduceCtorEq] at eventOf
      subst ev
      cases txOf
    | received =>
      simp only [Entry.event?, Option.some.injEq] at eventOf
      subst ev
      cases txOf
    | _ => cases eventOf
  simp only [recordedSyns, split, proj, txs, Entry.event?, Event.tx?, List.filterMap_append,
    List.filterMap_cons, List.filter_append, List.filter_cons, syn, ↓reduceIte]
  change (_ ++ x :: (txs (proj after)).filter (·.seg.isSyn)).getLast? = _
  rw [none, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

end StackAccept
