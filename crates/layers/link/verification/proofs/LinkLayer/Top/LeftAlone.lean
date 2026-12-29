import LinkLayer.Top.StateReads

/-! # A link with a frame of its own to send owes something

`arrive` leaves a control frame alone only while frames of the link's own wait in the link
(`linkConfigRel_arrive_spec`, `disabledV6EthConfigRel_arrive`). The rules then owe an ARP reply or a
Neighbor Advertisement, so the history is not finished (`LinkConfigRel.not_finished`,
`DisabledV6EthConfigRel.not_finished`). On bare IP the link has no frame of its own, so it leaves no frame
alone (`BareIpLogRel.nothing_to_prepare`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}

/-- A frame that waits is an ARP message or one of Neighbor Discovery. -/
private theorem owed_kinds (waits : 0 < s.owed_len.val) :
    owedArps (owedFrames s) ≠ [] ∨ owedNds (owedFrames s) ≠ [] := by
  have some_ : owedFrames s ≠ [] := by
    intro none_
    have := congrArg List.length none_
    simp only [owedFrames, ringElems, List.length_map, List.length_range, List.length_nil] at this
    omega
  obtain ⟨first, rest, eq⟩ := List.exists_cons_of_ne_nil some_
  rw [eq]
  cases first with
  | Arp a => exact .inl (by simp [owedArps])
  | Nd m => exact .inr (by simp [owedNds])

/-- Ethernet with IPv6. -/
theorem LinkConfigRel.not_finished (rel : LinkConfigRel c₀ s l h) (waits : 0 < s.owed_len.val) :
    ¬ (linkConfigRfc c₀).Finished l := by
  rintro ⟨cs', runs', done⟩
  obtain ⟨cs, runs, reads⟩ := rel.reads
  obtain ⟨own, body⟩ := rel
  have agree := (linkConfigRuns_agree runs runs').2
  have enabled : cs'.state.nd.ipv6Disabled = false :=
    (linkConfigRuns_agree body.runs runs').2.ipv6Disabled_eq ▸ body.inv.ipv6_enabled
  rcases owed_kinds waits with reply | advertisement
  · exact reply (reads.replies.mp (agree.arp_eq ▸ done.1.1))
  · refine advertisement (reads.advertisements ?_)
    have none_ := (done.2.2.2 enabled).1
    have same := agree.owedNa_perm
    rw [none_] at same
    exact same.eq_nil

/-- Ethernet without IPv6: only an ARP reply can wait. -/
theorem DisabledV6EthConfigRel.not_finished (rel : DisabledV6EthConfigRel c₀ s l h) (waits : 0 < s.owed_len.val) :
    ¬ (linkConfigRfc c₀).Finished l := by
  rintro ⟨cs', runs', done⟩
  obtain ⟨cs, runs, reads, none_, -⟩ := rel.reads
  have agree := (linkConfigRuns_agree runs runs').2
  rcases owed_kinds waits with reply | advertisement
  · exact reply (reads.replies.mp (agree.arp_eq ▸ done.1.1))
  · exact advertisement (reads.advertisements none_)

/-- Bare IP: no frame is ever the link's own. -/
theorem BareIpLogRel.nothing_to_prepare {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) (now : U64) :
    ¬ Machines.Calls.OwesPrepare lm.takes s now := by
  rintro ⟨hd, s', ran⟩
  obtain ⟨cs, body⟩ := rel
  exact absurd (Library.ok_pair_inj ((LinkLayerBareIp.bare_prepare_none body.inv now).symm.trans ran)).1 nofun

end LinkLayerForm
