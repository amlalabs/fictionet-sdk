import LinkLayer.Effect.MarkKept.Neighbors

/-! # The deferral mark is kept: the IPv6 addresses of the link -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkKept

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  {s : Link M A N O N6 R6 D6 Ow OU}

include mem

theorem refused_mark {now} {why} {r}
    (run :
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
        mem s now why = ok r) :
    r.deferred = s.deferred := by
  revert run
  unfold
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
  mark_walk s.deferred []

theorem new_own_mark {now} {address} {anycast} {r}
    (run : discovery.Link.new_own mem s now address anycast = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold discovery.Link.new_own
  mark_walk s.deferred [schedule_mark mem]

theorem withdraw_own_mark {address} {r}
    (run : discovery.Link.withdraw_own mem s address = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.withdraw_own
  mark_walk s.deferred []

theorem install_mark {now} {address} {anycast} {r}
    (run : discovery.Link.install mem s now address anycast = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.install
  mark_walk s.deferred [owe_up_mark mem, schedule_mark mem, drop_owed_na_mark mem, new_own_mark mem,
    withdraw_own_mark mem]

theorem withdraw_mark {address} {r}
    (run : discovery.Link.withdraw mem s address = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.withdraw
  mark_walk s.deferred [drop_owed_na_mark mem, withdraw_own_mark mem]

theorem request_mark {now} {request} {r}
    (run : discovery.Link.request mem s now request = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.request
  mark_walk s.deferred [install_mark mem, withdraw_mark mem]

theorem emit_dad_mark {now} {«at»} {out} {r}
    (run : discovery.Link.emit_dad mem s now «at» out = ok r) : r.1.deferred = s.deferred := by
  revert run
  unfold discovery.Link.emit_dad
  mark_walk s.deferred []

theorem found_duplicate_mark {«at»} {r}
    (run : discovery.Link.found_duplicate mem s «at» = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.found_duplicate
  mark_walk s.deferred [owe_up_mark mem]

end LinkMarkKept
