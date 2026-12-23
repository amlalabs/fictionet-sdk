import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.UdpEventOnce

/-! # UDP's log has one list of items

`UdpItemsOf log items` (RecordsOf.lean) reads the items of the text's records off the model's UDP log.
A log has one such list: each case of the relation ends the log with an event that no other case can
read. So the UDP items a call adds to the records are fixed by the model, like the rest.

The proof is that of `PublicUdpCrossing.unique` (part 3, UdpCrossedOnce.lean), case for case, with the
case of an accepted datagram added.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- An event of the log that passed nothing and is no send. -/
def QuietItem : PublicUdpEvent → Prop
  | .send _ | .model _ | .lookup (.waits ..) | .lookup (.refused ..) | .source (.deferred ..) => False
  | .source e => e.wrote = none ∧ e.refusedBelow = none ∧ e.passedUp = none
  | _ => True

theorem quietItem_source {e : PublicSourceEvent} (quiet : QuietItem (.source e)) :
    e.wrote = none ∧ e.refusedBelow = none ∧ e.passedUp = none := by
  cases e <;> first | exact quiet.elim | exact quiet

/-- What a log ending in one event crossed. -/
theorem UdpItemsOf.last_event {log : PublicUdpLog} {x : PublicUdpEvent} {c : List UdpItem} (h : UdpItemsOf (log ++ [x]) c) :
    (∃ item c', x = .model item ∧ UdpItemsOf log c' ∧ c = c' ++ [.ordinary item]) ∨
    (∃ event occ source wire request c', x = .source event ∧ event.wrote = some (occ, source, wire) ∧
      occ.Asks source request ∧ UdpItemsOf log c' ∧ c = c' ++ [.apart (.down (.unit request wire))]) ∨
    (∃ log' selected event occ source why request c', log = log' ++ [.source selected] ∧ x = .source event ∧
      selected.selects = some (occ, source) ∧ event.refusedBelow = some (occ, why) ∧ occ.Asks source request ∧
      UdpItemsOf log' c' ∧ c = c' ++ [.apart (.down (.request request)), .apart (.unsent why)]) ∨
    (∃ occ source clock c', x = .source (.deferred occ source clock) ∧ UdpItemsOf log c' ∧ c = c' ++ [.apart (.deferred clock)]) ∨
    (∃ occ source hop c', x = .lookup (.waits occ source hop) ∧ UdpItemsOf log c' ∧ c = c' ++ [.apart (.waiting hop.val)]) ∨
    (∃ log' event occ hop, log = log' ++ [.source event] ∧ x = .lookup (.refused occ hop) ∧
      event.refusedBelow = some (occ, .AddressUnreachable6) ∧ UdpItemsOf log' c) ∨
    (∃ event report c', x = .source event ∧ event.passedUp = some report ∧ UdpItemsOf log c' ∧ c = c' ++ [.apart (.up (.record report))]) ∨
    (QuietItem x ∧ UdpItemsOf log c) ∨
    (∃ sent c', x = .send sent ∧ UdpItemsOf log c' ∧ c = c' ++ [.accepted (datagramOf sent)]) := by
  generalize full : log ++ [x] = all at h
  cases h with
  | nil => simp at full
  | model item before =>
    obtain ⟨rfl, rfl⟩ := snoc_inj full
    exact .inl ⟨_, _, rfl, before, rfl⟩
  | wrote reads asks length before =>
    obtain ⟨rfl, rfl⟩ := snoc_inj full
    exact .inr (.inl ⟨_, _, _, _, _, _, rfl, reads, asks, before, rfl⟩)
  | refused selects_ reads asks before =>
    obtain ⟨rfl, rfl⟩ := snoc12_inj full
    exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl, selects_, reads, asks, before, rfl⟩))
  | later before =>
    obtain ⟨rfl, rfl⟩ := snoc_inj full
    exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, before, rfl⟩)))
  | waits before =>
    obtain ⟨rfl, rfl⟩ := snoc_inj full
    exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, before, rfl⟩))))
  | expired reads before =>
    obtain ⟨rfl, rfl⟩ := snoc12_inj full
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, reads, before⟩)))))
  | passedUp reads before =>
    obtain ⟨rfl, rfl⟩ := snoc_inj full
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, reads, before, rfl⟩))))))
  | quiet quiet before =>
    obtain ⟨rfl, rfl⟩ := snoc_inj full
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨quiet, before⟩)))))))
  | accepted sent before =>
    obtain ⟨rfl, rfl⟩ := snoc_inj full
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl, before, rfl⟩)))))))

/-- A log crossed one list only. -/
theorem UdpItemsOf.unique {log : PublicUdpLog} {c₁ : List UdpItem} (first : UdpItemsOf log c₁) :
    ∀ {c₂ : List UdpItem}, UdpItemsOf log c₂ → c₁ = c₂ := by
  induction first with
  | nil =>
    intro c₂ second
    generalize full : ([] : PublicUdpLog) = all at second
    cases second <;> first | rfl | simp at full
  | accepted sent _ ih =>
    intro c₂ second
    rcases second.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, _⟩ | ⟨_, _, _, _, _, _, _, _, _, same, _⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, _⟩ | ⟨quiet, _⟩ |
      ⟨_, _, same, before, rfl⟩
    · cases same
    · cases same
    · cases same
    · cases same
    · cases same
    · cases same
    · cases same
    · exact quiet.elim
    · cases same; rw [ih before]
  | model item _ ih =>
    intro c₂ second
    rcases second.last_event with ⟨_, _, same, before, rfl⟩ | ⟨_, _, _, _, _, _, same, _⟩ | ⟨_, _, _, _, _, _, _, _, _, same, _⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, _⟩ | ⟨quiet, _⟩ | ⟨_, _, same, _⟩
    · cases same; rw [ih before]
    all_goals first | cases same | exact quiet.elim
  | @wrote log crossed event occ source wire request reads asks length _ ih =>
    intro c₂ second
    rcases second.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, reads', asks', before, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, same, _, reads', _⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, reads', _⟩ | ⟨quiet, _⟩ | ⟨_, _, same, _⟩
    · cases same
    · cases same
      obtain ⟨rfl, rfl, rfl⟩ : occ = _ ∧ source = _ ∧ wire = _ := by simpa using reads.symm.trans reads'
      rw [ih before, asks.unique asks']
    · cases same; exact (wrote_not_refused reads reads').elim
    · cases same; cases reads
    · cases same
    · cases same
    · cases same; exact (wrote_not_passed reads reads').elim
    · rw [(quietItem_source quiet).1] at reads; cases reads
    · cases same
  | @refused log crossed selected event occ source why request selects_ reads asks _ ih =>
    intro c₂ second
    have second' : UdpItemsOf ((log ++ [.source selected]) ++ [.source event]) c₂ := by simpa using second
    rcases second'.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, reads', _⟩ |
      ⟨_, _, _, _, _, _, _, _, prefix_, same, selects', reads', asks', before, rfl⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, reads', _⟩ | ⟨quiet, _⟩ | ⟨_, _, same, _⟩
    · cases same
    · cases same; exact (wrote_not_refused reads' reads).elim
    · cases same
      obtain ⟨rfl, same'⟩ := snoc_inj prefix_
      cases same'
      obtain ⟨rfl, rfl⟩ : occ = _ ∧ source = _ := by simpa using selects_.symm.trans selects'
      obtain ⟨-, rfl⟩ : occ = occ ∧ why = _ := by simpa using reads.symm.trans reads'
      rw [ih before, asks.unique asks']
    · cases same; cases reads
    · cases same
    · cases same
    · cases same; exact (refused_not_passed reads reads').elim
    · rw [(quietItem_source quiet).2.1] at reads; cases reads
    · cases same
  | @later log crossed occ source clock _ ih =>
    intro c₂ second
    rcases second.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, reads', _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, same, _, reads', _⟩ |
      ⟨_, _, _, _, same, before, rfl⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, reads', _⟩ | ⟨quiet, _⟩ | ⟨_, _, same, _⟩
    · cases same
    · cases same; cases reads'
    · cases same; cases reads'
    · cases same; rw [ih before]
    · cases same
    · cases same
    · cases same; cases reads'
    · exact quiet.elim
    · cases same
  | @waits log crossed occ source hop _ ih =>
    intro c₂ second
    rcases second.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, _⟩ | ⟨_, _, _, _, _, _, _, _, _, same, _⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, before, rfl⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, _⟩ | ⟨quiet, _⟩ | ⟨_, _, same, _⟩
    · cases same
    · cases same
    · cases same
    · cases same
    · cases same; rw [ih before]
    · cases same
    · cases same
    · exact quiet.elim
    · cases same
  | @expired log crossed event occ hop reads _ ih =>
    intro c₂ second
    have second' : UdpItemsOf ((log ++ [.source event]) ++ [.lookup (.refused occ hop)]) c₂ := by simpa using second
    rcases second'.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, _⟩ | ⟨_, _, _, _, _, _, _, _, _, same, _⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, prefix_, same, _, before⟩ | ⟨_, _, _, same, _⟩ | ⟨quiet, _⟩ | ⟨_, _, same, _⟩
    · cases same
    · cases same
    · cases same
    · cases same
    · cases same
    · obtain ⟨rfl, -⟩ := snoc_inj prefix_
      exact ih before
    · cases same
    · exact quiet.elim
    · cases same
  | @passedUp log crossed event report reads _ ih =>
    intro c₂ second
    rcases second.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, reads', _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, same, _, reads', _⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, reads', before, rfl⟩ | ⟨quiet, _⟩ | ⟨_, _, same, _⟩
    · cases same
    · cases same; exact (wrote_not_passed reads' reads).elim
    · cases same; exact (refused_not_passed reads' reads).elim
    · cases same; cases reads
    · cases same
    · cases same
    · cases same
      obtain rfl : report = _ := by simpa using reads.symm.trans reads'
      rw [ih before]
    · rw [(quietItem_source quiet).2.2] at reads; cases reads
    · cases same
  | @quiet log crossed event quiet _ ih =>
    intro c₂ second
    rcases second.last_event with ⟨_, _, same, _⟩ | ⟨_, _, _, _, _, _, same, reads', _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, same, _, reads', _⟩ |
      ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩ | ⟨_, _, _, _, _, same, _⟩ | ⟨_, _, _, same, reads', _⟩ | ⟨-, before⟩ | ⟨_, _, same, _⟩
    · cases same; exact quiet.elim
    · cases same; rw [(quietItem_source quiet).1] at reads'; cases reads'
    · cases same; rw [(quietItem_source quiet).2.1] at reads'; cases reads'
    · cases same; exact quiet.elim
    · cases same; exact quiet.elim
    · cases same; exact quiet.elim
    · cases same; rw [(quietItem_source quiet).2.2] at reads'; cases reads'
    · exact ih before
    · cases same; exact quiet.elim

#print axioms UdpItemsOf.unique

end StackAccept
