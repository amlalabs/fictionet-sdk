import LinkLayer.Top.Ahead
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.RestsUntilReady

/-! # Link asks to be woken for an ARP lookup that is due

Three requests go for an IPv4 next hop, a second apart, and a second after the third Link tells IP that nobody answered, as
Linux does (`neigh_timer_handler`, net/core/neighbour.c, v6.12). `LookupDue c₀ l t`: by the history `l` a lookup is open at `t` and
its last request is a second old, or it has made more than three. Then Link asks to be woken at `t` or before. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c c₀ : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} {clock : U64} {l : List LinkConfigEv}
  {h : LinkCrossed} {t : Nat}

/-- Link has an IPv4 address, and there are requests for a next hop since its last answer or failure: more than three, or the last
one a second old at `t`. -/
def Overdue4 (q : _root_.Link.Calls.State) (t : Nat) : Prop :=
  q.addrs4 ≠ [] ∧ ∃ hop, hop.length = 4 ∧ arpAttempts q.arp.unanswered q.failed4 hop ≠ [] ∧
    (3 < (arpAttempts q.arp.unanswered q.failed4 hop).length ∨
      ∀ x ∈ arpAttempts q.arp.unanswered q.failed4 hop, x.2 + 1000 ≤ t)

def LookupDue (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (t : Nat) : Prop :=
  c₀.bareIp = false ∧ ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ Overdue4 cs.state t

private theorem exists_bytes4 {hop : _root_.Link.Bytes} (four : hop.length = 4) : ∃ address, bytes4 address = hop := by
  refine ⟨core.num.U32.from_be_bytes (Array.make 4#usize (hop.map _root_.Link.toWire) (by simpa using four)), ?_⟩
  have same : _root_.Link.ofWire ∘ _root_.Link.toWire = id := rfl
  simp [LinkLayerArp.bytes4_from_be_bytes, same]

private theorem timer_by_lookup (inv : StateInv c s q) (hold : c.unreachableMs ≤ 3000) (due : Overdue4 q t) :
    s.arp_due.val ≤ activeAt t := by
  obtain ⟨addressed, hop, four, open_, over⟩ := due
  obtain ⟨address, rfl⟩ := exists_bytes4 four
  obtain ⟨row, member, counts⟩ := (inv.nb_arp_counted address).resolve_left open_
  have pending : LinkEffect.isPending row.kept := by rw [counts.unresolved]; rfl
  obtain ⟨most, history⟩ := inv.nb_arp_attempts row member pending
  have some_ := List.length_pos_iff.mpr open_
  have enough := counts.enough
  obtain ⟨wanted, last, attempt⟩ := history (by omega)
  rw [counts.named] at attempt
  obtain ⟨entry, found, time⟩ := List.mem_map.mp (List.mem_of_getLast? attempt.last_attempt)
  have old := over.resolve_left (by omega) entry found
  have rests := LinkLayerTop.rests_until_ready inv (inv.unreachable_eq.symm.trans_le hold) member
  rw [LinkLayerTop.restsUntil, ite_eq_left pending, attempt.asked] at rests
  have held : 0 < s.addresses_len.val := by
    by_contra none_
    exact addressed (by simpa [Nat.eq_zero_of_not_pos none_] using inv.addrs4_perm)
  refine (inv.arp_due_bound held row member pending wanted).trans (activeAt_mono (rests.trans ?_))
  exact (Nat.min_le_right ..).trans (time ▸ old)

private theorem wake_by_timer (due : s.arp_due.val ≤ activeAt t) :
    (LinkEffect.plainWake s).val ≠ U64.max ∧ (LinkEffect.plainWake s).val ≤ t := by
  have plain : (LinkEffect.plainWake s).val ≤ s.arp_due.val := by
    unfold LinkEffect.plainWake
    split
    · exact Nat.zero_le _
    · split <;> scalar_tac
  have := U64.max_eq
  unfold activeAt at due
  omega

/-- The ticks a link starts with change nothing about it. -/
theorem LookupDue.after_start {start : List LinkConfigEv} (late : LookupDue c₀ l t) (ticks : OnlyTicks start)
    (taught : TaughtLate c₀ l) (allowed : (linkConfigRfc c₀).Allowed (start ++ l)) : LookupDue c₀ (start ++ l) t := by
  obtain ⟨ether, _, runs, due⟩ := late
  obtain ⟨cs, whole⟩ := allowed
  obtain ⟨_, runs', same⟩ := ticks_left_out ticks taught whole
  have agree := (linkConfigRuns_agree runs runs').2
  rw [Overdue4, agree.addrs4_eq, agree.arp_eq, agree.failed4_eq] at due
  obtain rfl | ⟨-, -, -, -, _, rfl⟩ := same <;> exact ⟨ether, _, whole, due⟩

theorem LinkClockRel.wake_by_lookup (rel : LinkClockRel c₀ s clock l h) (hold : c₀.unreachableMs ≤ 3000)
    (free : LinkEffect.deferredAt s.deferred s.now = false) :
    ∃ w, lm.layer.wake s = ok w ∧ ∀ t, LookupDue c₀ l t → w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨_, body⟩ := rel
  refine ⟨_, LinkEffect.wake_plain lm.mem s free, fun t ⟨_, _, runs, due⟩ => wake_by_timer ?_⟩
  have agree := (linkConfigRuns_agree runs body.at_target.runs).2
  rw [Overdue4, agree.addrs4_eq, agree.arp_eq, agree.failed4_eq] at due
  exact timer_by_lookup (s := { s with now := clock }) body.at_target.inv hold due

theorem DisabledV6EthClockRel.wake_by_lookup (rel : DisabledV6EthClockRel c₀ s clock l h) (hold : c₀.unreachableMs ≤ 3000)
    (free : LinkEffect.deferredAt s.deferred s.now = false) :
    ∃ w, lm.layer.wake s = ok w ∧ ∀ t, LookupDue c₀ l t → w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨_, body⟩ := rel.at_target
  refine ⟨_, LinkEffect.wake_plain lm.mem s free, fun t ⟨_, _, runs, due⟩ => wake_by_timer ?_⟩
  have agree := (linkConfigRuns_agree runs body.runs).2
  rw [Overdue4, agree.addrs4_eq, agree.arp_eq, agree.failed4_eq] at due
  exact timer_by_lookup (s := LinkLayerDisabledV6Eth.shadowLink { s with now := clock }) body.inv.shadow hold due

/-- Bare IP looks up no address. -/
theorem BareIpLogRel.no_lookup_due {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) : ¬ LookupDue c₀ l t := by
  obtain ⟨_, body⟩ := rel
  exact fun due => Bool.noConfusion (body.inv.bareIp_true.symm.trans due.1)

#print axioms LinkClockRel.wake_by_lookup
#print axioms DisabledV6EthClockRel.wake_by_lookup

end LinkLayerForm
