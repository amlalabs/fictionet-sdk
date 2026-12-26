import LinkLayer.Top.Forgotten6
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.NotCooling
import LinkLayer.Top.StillAsks6

/-! # What the rules' record shows of an IPv6 hop that Link still asks for

Link still asks for the hop (`StillAsks6`), owes IP no notice, and its timer has not gone. Then the record of the same Link
says why (`WaitRecorded6`): the hop is looked up, or every place of the Neighbor Cache is kept by a router of the list or by
the lookup of another neighbor, which has no failure in force. Or no address of the host is assigned to ask from
(`NoneAssigned6`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerState LinkLayerNdCore LinkLayerForm

set_option autoImplicit false

namespace LinkLayerTop

/-- The lookup of `b` keeps its place at `now`: its last solicitation went less than RetransTimer ago, or it is owed one and
may not send it yet. More than eight others may have lost their places since they were solicited: then Link does not know
when `b` was. -/
def LookupKeepsPlace (n : _root_.Link.Calls.NdState) (now : Nat) (b : _root_.Link.Nd.Ip6) : Prop :=
  n.sent b ≤ 3 ∧ now < n.since b + n.vars.retransTimer ∧
    ((b, .multicastNs) ∈ n.owedNs → (∃ t ∈ (n.nsTimes b).getLast?, now < t + n.vars.retransTimer) ∨
      ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ b ∉ others ∧ 8 < others.length ∧
        ∀ c ∈ others, ∃ t ∈ n.lost c, now < t + n.vars.retransTimer)

/-- No IPv6 address of the host is assigned. -/
def NoneAssigned6 (link : ArrayLink) : Prop :=
  ∀ i < link.nd.own_len.val, ∀ own, link.nd.own.val[i]? = some own → own.state ≠ .Assigned

/-- The rules' state at a hop `a` that Link still asks for at `now`. -/
def WaitRecorded6 (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6) (now : Nat) : Prop :=
  (∃ e, n.cache a = some e ∧ e.reach = .incomplete) ∨
    n.cache a = none ∧ n.routers a = none ∧
      ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ 8 ≤ others.length ∧ ∀ b ∈ others, ∃ e, n.cache b = some e ∧ ¬ n.CoolingDown b now ∧
        ((n.routers b).isSome = true ∨ e.reach = .incomplete ∧ LookupKeepsPlace n now b)

variable {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed} {address : U128} {t : U64}
  {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}

/-- An entry that is looked up, on the record. -/
private theorem looked_up (inv : StateInv c s q) {row : nd.Neighbour6} (member : row ∈ s.nd.cache.val)
    (some_ : row.address ≠ 0#u128) (looks : LooksUp row) :
    ∃ e, q.nd.cache (ip6Of row.address) = some e ∧ e.reach = .incomplete := by
  refine ⟨readEntry row.entry, by rw [cache_of_mem inv member some_, looks.2]; rfl, ?_⟩
  simp [readEntry, readReach, looks.1]

private theorem recorded (inv : StateInv c s q) (early : t.val < s.due.val) (told : s.owed_up_len.val = 0)
    (known : ∀ {b e}, q.nd.cache b = some e → ¬ q.nd.CoolingDown b t.val) {u : U64}
    (asks : 0 < s.owed_up_len.val ∨ RowOpen6 s address ∨ noSource s.nd = true ∨ NoPlace6 s u address) :
    NoneAssigned6 s ∨ WaitRecorded6 q.nd (ip6Of address) t.val := by
  cases source : noSource s.nd with
  | true =>
    refine .inl fun i inside own read is => ?_
    have := (sourceIn_eq_zero inv.own_used).mp (of_decide_eq_true source) own
      (List.mem_of_getElem? ((List.getElem?_take_of_lt inside).trans read))
    simp [isAssigned, is] at this
  | false =>
  refine .inr ?_
  rcases asks with owed | ⟨some_, row, member, looks, rfl⟩ | none_ | none_
  · omega
  · exact .inl (looked_up inv member some_ looks)
  · exact absurd none_ (by simp [source])
  have eight : s.nd.cache.val.length = 8 := s.nd.cache.property
  refine .inr ⟨?_, ?_, s.nd.cache.val.map fun row => ip6Of row.address, ?_, by simp [eight], fun b other => ?_⟩
  · rw [inv.cache_eq, List.find?_eq_none.mpr fun row member => ?_, Option.bind_none]
    simpa using fun _ same => (none_.rows row member).2.1 (ip6Of_inj same)
  · rw [inv.routers_eq, List.find?_eq_none.mpr fun router member => ?_, Option.map_none]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
    exact fun some_ same => none_.unlisted ⟨ip6Of_inj same ▸ some_, router, member, ip6Of_inj same⟩
  · refine List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun i j first second lt same => ?_)
    exact inv.cache_nodup i j (eight ▸ first) (eight ▸ second) lt.ne _ _ (List.getElem?_eq_getElem first)
      (List.getElem?_eq_getElem second) (none_.rows _ (List.getElem_mem _)).1 (none_.rows _ (List.getElem_mem _)).1
      (ip6Of_inj same)
  · obtain ⟨row, member, rfl⟩ := List.mem_map.mp other
    obtain ⟨some_, -, live, keeps, -⟩ := none_.rows row member
    by_cases listed : Listed s.nd row.address
    · have cached := (cache_of_mem inv member some_).trans (by rw [live]; rfl : _ = some (readEntry row.entry))
      refine ⟨_, cached, known cached, .inl ?_⟩
      obtain ⟨-, router, there, same⟩ := listed
      rw [inv.routers_eq, Option.isSome_map, List.find?_isSome]
      exact ⟨router, there, by simp [same, some_]⟩
    have looks : LooksUp row := ⟨keeps.resolve_right listed, live⟩
    obtain ⟨e, cached, reach⟩ := looked_up inv member some_ looks
    have fields := inv.cache_fields row member some_
    have owed (owed : (ip6Of row.address, .multicastNs) ∈ q.nd.owedNs) :=
      owed_lately inv (not_awaitsTest source) (.inr early) owed
    refine ⟨e, cached, known cached, .inr ⟨reach, fields.sent_eq live ▸ fields.sent_le, ?_, (owed · |>.2)⟩⟩
    cases wants : row.want_ns with
    | Nothing =>
      have runs := timer_runs inv source early member some_ live
      rw [inv.vars_eq, ← fields.since_eq live wants]
      simpa [ranOut, lasts, looks.1] using runs
    | Unicast => exact absurd looks.1 (fields.unicast_resolved wants)
    | Multicast =>
      exact (owed (inv.owedNs_perm.mem_iff.mpr (List.mem_filterMap.mpr ⟨row, member, by simp [some_, wants, readSolicit]⟩))).1

/-- While an Ethernet link still asks for a hop, its record shows why. -/
theorem _root_.LinkLayerForm.LinkClockRel.wait_recorded6 {target u : U64} (rel : LinkClockRel c₀ s target l h)
    (past : target.val ≤ t.val) (early : t.val < s.due.val) (told : s.owed_up_len.val = 0) (late : s.now.val ≤ u.val)
    (asks : StillAsks6 s address u) :
    NoneAssigned6 s ∨ ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      WaitRecorded6 cs.state.nd (ip6Of address) t.val := by
  obtain ⟨cs, body⟩ := rel
  have there := body.at_target
  exact (recorded there.inv early told (body.not_cooling · past)
    (asks.owed.imp_right (.imp_right (.imp_right fun lacks =>
      (lacks late).kept body.clock_le rfl rfl rfl fun _ => .inl)))).imp_right (⟨cs, there.runs, ·⟩)

/-- Without IPv6 the host has no address. -/
theorem _root_.LinkLayerForm.DisabledV6EthClockRel.none_assigned6 {target : U64}
    (rel : DisabledV6EthClockRel c₀ s target l h) : NoneAssigned6 s := by
  obtain ⟨_, there⟩ := rel.at_target
  have none_ : s.nd.own_len = 0#usize := there.inv.nd_empty.own_len_zero
  exact fun _ inside => by simp [none_] at inside

#print axioms LinkLayerForm.LinkClockRel.wait_recorded6
#print axioms LinkLayerForm.DisabledV6EthClockRel.none_assigned6

end LinkLayerTop
