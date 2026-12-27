import Library
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want_retry

/-! # The layer's `want_retry`: `want`, and when to ask again -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- When a send that waits is asked again: at the link's wake if that is to come, else when the link
makes progress. -/
def retryAt (now wake : U64) : layer.Retry :=
  if now.val < wake.val ∧ wake.val ≠ U64.max then .At wake else .OnLowerProgress

/-- `want_retry` is `want`, answering `retryAt` of the wake it leaves. -/
theorem want_retry_of_want {s next : Link M A N O N6 R6 D6 Ow OU} {now wake : U64}
    {request : fictionet_interface_packets.Frame U32}
    (wants : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem s now request = ok next)
    (wakes : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem next = ok wake) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem s now request =
      ok (some (retryAt next.now wake), next) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry retryAt
  rw [wants, bind_ok, wakes, bind_ok]
  have greatest : (wake != core.num.U64.MAX) = true ↔ wake.val ≠ U64.max := by
    have max : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    rw [bne_iff_ne]
    exact not_congr ⟨fun same => by rw [same, max], fun same => UScalar.eq_of_val_eq (same.trans max.symm)⟩
  by_cases later : wake > next.now
  · have : next.now.val < wake.val := later
    by_cases last : (wake != core.num.U64.MAX) = true
    · rw [ite_eq_left later, ite_eq_left last, ite_eq_left ⟨this, greatest.mp last⟩]
    · rw [ite_eq_left later, ite_eq_right last, ite_eq_right fun both => last (greatest.mpr both.2)]
  · rw [ite_eq_right later, ite_eq_right fun both => later both.1]

/-- A run of `want_retry` leaves what `want` leaves. -/
theorem want_of_want_retry {s next : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {answer : Option layer.Retry}
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem s now request =
      ok (answer, next)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem s now request = ok next := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at ran
  obtain ⟨_, wants, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split_ifs at ran <;> (cases (Library.ok_pair_inj ran).2; exact wants)

end LinkLayerTop
