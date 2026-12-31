import LinkLayer.Effect.Address4
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Arp
import LinkLayer.Effect.AskAt
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Merge
import LinkLayer.Effect.MarkKept.Base
import LinkLayer.Effect.Owe
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.WriteRequest
import Library

/-! # The deferral mark is kept: the ARP half of the link and its IPv4 settings -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkKept

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  {s : Link M A N O N6 R6 D6 Ow OU}

include mem

theorem advance_mark {now} {r}
    (run : Link.advance mem s now = ok r) : r.deferred = s.deferred := by
  rw [LinkEffect.advance_eq] at run
  cases Library.ok_inj run
  rfl

theorem ask_at_mark {«at»} {r}
    (run : Link.ask_at mem s «at» = ok r) : r.deferred = s.deferred :=
  LinkEffect.ask_at_keeps_parts mem run .deferred (by decide)

theorem forget_neighbour_hint_mark {«at»} {r}
    (run : Link.forget_neighbour_hint mem s «at» = ok r) : r.deferred = s.deferred := by
  revert run
  unfold Link.forget_neighbour_hint
  mark_walk s.deferred []

theorem resolve4_mark {now} {address} {r}
    (run : Link.resolve4 mem s now address = ok r) : r.deferred = s.deferred := by
  have hdue : ∀ {s1}, LinkEffect.Resolve4Due mem s now s1 → s1.deferred = s.deferred := fun due => by
    cases due with
    | skip => rfl
    | fail _ h => exact LinkEffect.fail_due_arp_keeps_parts mem h .deferred (by decide)
  cases (LinkEffect.resolve4_effect mem ..).mp run with
  | group => rfl
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | full _ _ _ _ _ _ _ _ _ ask due =>
    have h1 := hdue due
    exact (ask_at_mark mem ask :).trans h1
  | taken _ _ _ _ _ _ tail due =>
    have h1 := hdue due
    cases tail with
    | write _ _ _ _ forget _ _ _ ask =>
      exact ((ask_at_mark mem ask :).trans (forget_neighbour_hint_mark mem forget :)).trans h1
    | noCredit => exact h1

theorem pop_owed_mark {offset} {r}
    (run : Link.pop_owed mem s offset = ok r) : r.2.deferred = s.deferred :=
  LinkEffect.pop_owed_keeps_parts mem run .deferred (by decide)

theorem remember_neighbour_mark {«at»} {r}
    (run : Link.remember_neighbour mem s «at» = ok r) : r.deferred = s.deferred := by
  cases (LinkEffect.remember_neighbour_effect mem ..).mp run
  all_goals rfl

theorem forget_failure_mark {address} {r}
    (run : Link.forget_failure mem s address = ok r) : r.deferred = s.deferred := by
  rw [((LinkEffect.forget_failure_effect mem ..).mp run).frame]

theorem merge_mark {address} {link} {now} {insert} {announced} {r}
    (run : Link.merge mem s address link now insert announced = ok r) : r.2.deferred = s.deferred := by
  obtain ⟨_, _⟩ := r
  cases (LinkEffect.merge_effect mem ..).mp run
  all_goals first | rfl | grind [→ remember_neighbour_mark, → forget_failure_mark]

theorem owe_mark {owed} {r}
    (run : Link.owe mem s owed = ok r) : r.2.deferred = s.deferred :=
  LinkEffect.owe_keeps_parts mem run .deferred (by decide)

theorem arp_mark {now} {p} {r}
    (run : Link.arp mem s now p = ok r) : r.deferred = s.deferred := by
  cases (LinkEffect.arp_effect mem ..).mp run with
  | toUs _ _ _ _ _ _ merge _ add answer =>
    have first_ := merge_mark mem merge
    cases add with
    | merged => cases answer with
      | request _ owe => exact (owe_mark mem owe).trans first_
      | other => exact first_
    | added learn => cases answer with
      | request _ owe => exact ((owe_mark mem owe).trans (merge_mark mem learn)).trans first_
      | other => exact (merge_mark mem learn).trans first_
  | _ => first | rfl | exact merge_mark mem ‹_›

theorem write_request_mark {out} {r}
    (run : Link.write_request mem s out = ok r) : r.1.deferred = s.deferred := by
  obtain ⟨_, _⟩ := r
  obtain ⟨at_, count, -, -, same, other⟩ := LinkEffect.write_request_effect mem run
  by_cases none_ : at_ = count
  · rw [same none_]
  · exact (other none_).keeps .deferred (by decide)

theorem fail_due_arp_mark {now} {r}
    (run : Link.fail_due_arp mem s now = ok r) : r.deferred = s.deferred :=
  LinkEffect.fail_due_arp_keeps_parts mem run .deferred (by decide)

theorem request_header_mark {r}
    (run : Link.request_header mem s = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.request_header
  mark_walk s.deferred [fail_due_arp_mark mem]

theorem destination_for_send_mark {hop} {r}
    (run : Link.destination_for_send mem s hop = ok r) : r.2.deferred = s.deferred := by
  cases (LinkEffect.destination_for_send_effect mem ..).mp run
  all_goals first | rfl | grind [→ remember_neighbour_mark]

theorem address4_mark {request} {r}
    (run : Link.address4 mem s request = ok r) : r.deferred = s.deferred :=
  LinkEffect.address4_keeps_parts mem run .deferred (by decide)

theorem set_hardware_addr_mark {address} {r}
    (run : Link.set_hardware_addr mem s address = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.set_hardware_addr
  mark_walk s.deferred []

theorem trim_neighbours_mark {r}
    (run : Link.trim_neighbours mem s = ok r) : r.deferred = s.deferred := by
  cases (LinkEffect.trim_neighbours_effect mem ..).mp run
  all_goals rfl

private theorem broadcasts_loop_mark {from_ last : Link M A N O N6 R6 D6 Ow OU} {k}
    (run : LinkEffect.SetIpv4BroadcastsLoopRun mem from_ k last) : last.deferred = from_.deferred := by
  induction run with
  | done _ => rfl
  | clear _ forgot _ _ _ hint _ _ _ _ ih =>
    exact (ih.trans (forget_neighbour_hint_mark mem hint :)).trans (congrArg (·.deferred) forgot.frame)
  | keep _ forgot _ _ _ _ _ ih => exact ih.trans (congrArg (·.deferred) forgot.frame)

theorem set_ipv4_broadcasts_mark {broadcasts} {r}
    (run : Link.set_ipv4_broadcasts mem s broadcasts = ok r) : r.deferred = s.deferred := by
  obtain ⟨w, ran⟩ := (LinkEffect.set_ipv4_broadcasts_effect mem ..).mp run
  rw [ran.outEq]
  exact (trim_neighbours_mark mem ran.trimCall).trans (broadcasts_loop_mark mem ran.loopRun :)

theorem set_receive_limit_mark {limit} {r}
    (run : Link.set_receive_limit mem s limit = ok r) : r.deferred = s.deferred :=
  LinkEffect.set_receive_limit_keeps_parts mem run .deferred (by decide)

end LinkMarkKept
