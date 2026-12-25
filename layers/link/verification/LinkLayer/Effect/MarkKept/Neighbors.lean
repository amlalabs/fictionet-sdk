import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.OweParameters
import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Effect.MarkFree.PruneOwed
import LinkLayer.Effect.MarkFree.Timers
import LinkLayer.Effect.MarkKept.Base
import LinkLayer.Effect.Owe
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Schedule

/-! # The deferral mark is kept: the neighbours of IPv6, their timers and the routers -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkKept

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  {s : Link M A N O N6 R6 D6 Ow OU}

include mem

theorem queue_up_mark {item} {limit} {r}
    (run : Link.queue_up mem s item limit = ok r) : r.2.deferred = s.deferred :=
  LinkEffect.queue_up_keeps_parts mem run .deferred (by decide)

theorem owe_up_mark {item} {r}
    (run : Link.owe_up mem s item = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.owe_up
  mark_walk s.deferred [queue_up_mark mem]

theorem schedule_mark {«at»} {r}
    (run : Link.schedule mem s «at» = ok r) : r.deferred = s.deferred :=
  LinkEffect.schedule_keeps_parts mem run .deferred (by decide)

theorem drop_owed_na_mark {address} {r}
    (run : discovery.Link.drop_owed_na mem s address = ok r) : r.deferred = s.deferred :=
  LinkEffect.drop_owed_na_keeps_parts mem run .deferred (by decide)

theorem owe_parameters_mark {r}
    (run : discovery.Link.owe_parameters mem s = ok r) : r.deferred = s.deferred :=
  LinkEffect.owe_parameters_keeps_parts mem run .deferred (by decide)

theorem routers_changed_mark {«by»} {r}
    (run : discovery.Link.routers_changed mem s «by» = ok r) : r.deferred = s.deferred :=
  LinkEffect.routers_changed_keeps_parts mem run .deferred (by decide)

theorem note_ns_evicted_mark {ns_spaced_from} {r}
    (run : discovery.Link.note_ns_evicted mem s ns_spaced_from = ok r) : r.deferred = s.deferred := by
  cases s
  exact of_free (LinkMarkFree.noteNsEvicted_mark ..) run

theorem apply6_mark {now} {address} {after1} {actions} {confirmed} {r}
    (run : discovery.Link.apply6 mem s now address after1 actions confirmed = ok r) : r.deferred = s.deferred := by
  cases s
  exact of_free (LinkMarkFree.apply6_mark ..) run

theorem resolve6_now_mark {now} {address} {r}
    (run : discovery.Link.resolve6_now mem s now address = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.resolve6_now
  mark_walk s.deferred [note_ns_evicted_mark mem, apply6_mark mem]

theorem neighbour_timer_mark {now} {n} {r}
    (run : discovery.Link.neighbour_timer mem s now n = ok r) : r.deferred = s.deferred := by
  cases s
  exact of_free (LinkMarkFree.neighbourTimer_mark ..) run

theorem timers_mark {now} {r}
    (run : discovery.Link.timers mem s now = ok r) : r.deferred = s.deferred := by
  cases s
  exact of_free (LinkMarkFree.timers_mark ..) run

theorem resolve6_mark {now} {address} {r}
    (run : discovery.Link.resolve6 mem s now address = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.resolve6
  mark_walk s.deferred [resolve6_now_mark mem, timers_mark mem]

theorem emit_ns_mark {now} {place} {out} {r}
    (run : discovery.Link.emit_ns mem s now place out = ok r) : r.1.deferred = s.deferred := by
  revert run
  unfold discovery.Link.emit_ns
  mark_walk s.deferred []

theorem emit_rs_mark {now} {out} {r}
    (run : discovery.Link.emit_rs mem s now out = ok r) : r.1.deferred = s.deferred := by
  revert run
  unfold discovery.Link.emit_rs
  mark_walk s.deferred []

theorem expire_anycast_owed_mark {now} {r}
    (run : discovery.Link.expire_anycast_owed mem s now = ok r) : r.deferred = s.deferred :=
  LinkEffect.expire_anycast_owed_keeps_parts mem run .deferred (by decide)

theorem prune_owed_mark {now} {r}
    (run : discovery.Link.prune_owed mem s now = ok r) : r.deferred = s.deferred := by
  cases s
  exact of_free (LinkMarkFree.pruneOwed_mark ..) run

theorem sending6_mark {now} {address} {destination} {r}
    (run : discovery.Link.sending6 mem s now address destination = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.sending6
  mark_walk s.deferred [apply6_mark mem, neighbour_timer_mark mem]

theorem owe_nd_mark {out} {r}
    (run : discovery.Link.owe_nd mem s out = ok r) : r.2.deferred = s.deferred :=
  LinkEffect.owe_nd_keeps_parts mem run .deferred (by decide)

end LinkMarkKept
