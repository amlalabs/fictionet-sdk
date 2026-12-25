import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Header
import LinkLayer.Effect.MarkKept.Arp
import LinkLayer.Effect.MarkKept.Messages
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Pull
import LinkLayer.Effect.WrapResolved

/-! # The deferral mark is kept: every call but `deferred` and `unblocked` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkKept

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  {s : Link M A N O N6 R6 D6 Ow OU}

include mem

theorem want_mark {now} {request} {r}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem s now request = ok r) :
    r.deferred = s.deferred := by
  revert run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  mark_walk s.deferred [advance_mark mem, resolve4_mark mem, resolve6_mark mem]

theorem prepare_header_mark {request} {r}
    (run : Link.prepare_header mem s request = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.prepare_header
  mark_walk s.deferred [remember_neighbour_mark mem]

theorem header_mark {request} {r}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s request = ok r) :
    r.2.deferred = s.deferred := by
  revert run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  mark_walk s.deferred [prepare_header_mark mem]

theorem write_nd_ready_mark {now} {out} {r}
    (run : discovery.Link.write_nd_ready mem s now out = ok r) : r.2.1.deferred = s.deferred := by
  revert run
  unfold discovery.Link.write_nd_ready
  mark_walk s.deferred [emit_dad_mark mem, emit_ns_mark mem, emit_rs_mark mem]

theorem emit_mark {now} {out} {r}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem s now out = ok r) :
    r.1.deferred = s.deferred := by
  revert run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  mark_walk s.deferred [advance_mark mem, pop_owed_mark mem, write_request_mark mem, write_nd_ready_mark mem]

theorem prepare_mark {now} {r}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = ok r) :
    r.2.deferred = s.deferred := by
  obtain ⟨_, _⟩ := r
  have settled {s1 s2 s3} (settle : LinkEffect.PrepareSettle mem s now s1 s2 s3) : s3.deferred = s.deferred := by
    have pruned : s3.deferred = s2.deferred := by
      cases settle.prune with
      | owed _ run => exact prune_owed_mark mem run
      | empty => rfl
    have timed : s2.deferred = s1.deferred := by
      cases settle.timers with
      | due _ run => exact timers_mark mem run
      | early => rfl
    exact (pruned.trans timed).trans (advance_mark mem settle.advance)
  have asked {t header next} {at_ : U64} (arp : LinkEffect.PrepareArp mem at_ t header next) :
      next.deferred = t.deferred := by
    cases arp with
    | quiet => rfl
    | request _ run => exact request_header_mark mem run
  have held {t next} {at_ : U64} (is : LinkEffect.PrepareHeld mem at_ t next) : next.deferred = t.deferred := by
    cases is <;> rfl
  cases (LinkEffect.prepare_effect mem ..).mp run with
  | owed settle | nd settle => exact settled settle
  | due settle _ _ _ _ _ _ arp => exact (asked arp :).trans (settled settle :)
  | idle settle _ _ _ arp => exact (asked arp).trans (settled settle)
  | held settle _ is => exact (held is).trans (settled settle)

theorem want_retry_mark {now} {request} {r}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem s now request = ok r) :
    r.2.deferred = s.deferred := by
  revert run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
  mark_walk s.deferred [want_mark mem]

theorem wrapping6_mark {now} {hop} {out} {r}
    (run : Link.wrapping6 mem s now hop out = ok r) : r.deferred = s.deferred := by
  revert run
  unfold Link.wrapping6
  mark_walk s.deferred [advance_mark mem, sending6_mark mem]

theorem wrap_resolved_mark {now} {request} {«to»} {out} {r}
    (run : Link.wrap_resolved mem s now request «to» out = ok r) : r.1.deferred = s.deferred := by
  cases (LinkEffect.wrap_resolved_effect mem ..).mp run
  all_goals first | rfl | grind [→ wrapping6_mark]

theorem wrap_mark {now} {request} {out} {r}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out = ok r) :
    r.1.deferred = s.deferred := by
  revert run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  mark_walk s.deferred [destination_for_send_mark mem, wrap_resolved_mark mem]

theorem arp_frame_mark {p} {r}
    (run : Link.arp_frame mem s p = ok r) : r.deferred = s.deferred := by
  revert run
  unfold Link.arp_frame
  mark_walk s.deferred [timers_mark mem, arp_mark mem, prune_owed_mark mem]

theorem client_mark {«from»} {kind} {cast} {data} {r}
    (run : Link.client mem s «from» kind cast data = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.client
  mark_walk s.deferred [arp_frame_mark mem, discovery_mark mem]

theorem arrive_short_mark {octets} {r}
    (run : Link.arrive_short mem s octets = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.arrive_short
  mark_walk s.deferred [client_mark mem]

theorem arrive_mark {now} {below} {r}
    (run :
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        mem s now below = ok r) :
    r.2.deferred = s.deferred := by
  cases (LinkEffect.arrive_effect mem ..).mp run with
  | overLimitIp | ip => rfl
  | overLimitEth _ _ adv | fast4 _ _ adv => exact (advance_mark mem adv :)
  | short _ _ adv _ _ _ run => exact (arrive_short_mark mem run).trans (advance_mark mem adv :)
  | eth _ _ adv _ eth =>
    have first_ := advance_mark mem adv
    cases eth with
    | client _ _ _ _ _ _ _ handed => exact (client_mark mem handed).trans first_
    | _ => exact first_

theorem pull_owed_mark {now} {r}
    (run : Link.pull_owed mem s now = ok r) : r.2.deferred = s.deferred := by
  obtain ⟨_, _⟩ := r
  have passed {timed swept} (passes : LinkEffect.Swept mem s now timed swept) : swept.deferred = s.deferred := by
    have timers := passes.timers
    have arp := passes.arp
    split at timers <;> split at arp <;> grind [→ timers_mark, → fail_due_arp_mark, LinkEffect.advancedLink]
  cases (LinkEffect.pull_owed_effect mem ..).mp run with
  | nothing passes => exact passed passes
  | up passes _ _ _ _ _ retry =>
    have popped := congrArg Link.deferred (LinkEffect.retryAfterPop_fields mem (by rfl) retry)
    exact popped.trans (passed passes :)

theorem pull_mark {now} {r}
    (run :
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        mem s now = ok r) :
    r.2.deferred = s.deferred := by
  revert run
  unfold
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  mark_walk s.deferred [pull_owed_mark mem]

theorem send_to_mark {request} {r}
    (run : Link.send_to mem s request = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.send_to
  mark_walk s.deferred [prepare_header_mark mem]

theorem drop_unsent_mark {now} {r}
    (run : Link.drop_unsent mem s now = ok r) : r.deferred = s.deferred := by
  revert run
  unfold Link.drop_unsent
  mark_walk s.deferred [emit_mark mem, request_header_mark mem]

theorem dad_refused_mark {now} {«at»} {r}
    (run : discovery.Link.dad_refused mem s now «at» = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.dad_refused
  mark_walk s.deferred []

theorem unsent_mark {now} {why} {r}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent mem s now why = ok r) :
    r.deferred = s.deferred := by
  revert run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
  mark_walk s.deferred [advance_mark mem, dad_refused_mark mem, drop_unsent_mark mem]

theorem confirm6_mark {now} {confirm} {r}
    (run : discovery.Link.confirm6 mem s now confirm = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.confirm6
  mark_walk s.deferred [apply6_mark mem]

theorem call_mark {now} {call} {r}
    (run : Link.call mem s now call = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold Link.call
  mark_walk s.deferred [advance_mark mem, address4_mark mem, request_mark mem, confirm6_mark mem]

end LinkMarkKept
