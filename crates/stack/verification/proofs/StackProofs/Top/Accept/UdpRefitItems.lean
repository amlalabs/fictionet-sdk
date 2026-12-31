import StackProofs.Top.Accept.UdpCallItems

/-! # The refits that an open or a close adds to the calls on record

They say nothing of a port, a permission, a datagram or an error, and they come last in the items.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {items : List UdpItem}

/-- The item is a question for other queues, or the answer. -/
inductive IsRefit : UdpEv → Prop
  | asked (slot octets : Nat) : IsRefit (.above (.call (.inl (.inr (.refit slot octets)))))
  | told (done : Bool) : IsRefit (.up (.answer (.inl (.inr (.refitted done)))))

private theorem calls_none : ∀ {more : List UdpEv}, (∀ e ∈ more, IsRefit e) →
    udpCalls more = [] ∧ ∀ slot now, permittedAt slot more now = now
  | [], _ => ⟨rfl, fun _ _ => rfl⟩
  | e :: _, each => by
    obtain ⟨calls, permitted⟩ := calls_none fun e here => each e (.tail _ here)
    cases each e (.head _) <;> exact ⟨by rw [udpCalls.eq_2 _ _ (by simp), calls], fun slot now => by
      rw [permittedAt.eq_6 _ _ _ _ (by simp), permitted]⟩

theorem udpCalls_append_refits (log : List UdpEv) {more : List UdpEv} (refits : ∀ e ∈ more, IsRefit e) :
    udpCalls (log ++ more) = udpCalls log := by
  fun_induction udpCalls log with
  | case1 _ _ _ ih => simp [udpCalls, ih]
  | case2 e rest single ih =>
    rw [List.cons_append, udpCalls.eq_2, ih]
    rintro call answer tail is was
    cases rest with
    | nil => cases refits _ ((show more = _ from was) ▸ List.mem_cons_self)
    | cons b tail' => exact single call answer tail' is (by rw [(List.cons.inj was).1])
  | case3 => exact (calls_none refits).1

theorem permittedAt_append_refits (slot : Usize) (log : List UdpEv) {more : List UdpEv} (refits : ∀ e ∈ more, IsRefit e)
    (now : Bool) : permittedAt slot (log ++ more) now = permittedAt slot log now := by
  fun_induction permittedAt slot log now with
  | case1 _ _ _ _ ih => simpa [permittedAt] using ih
  | case2 e rest now single ih =>
    rw [List.cons_append, permittedAt.eq_6, ih]
    rintro call answer tail is was
    cases rest with
    | nil => cases refits _ ((show more = _ from was) ▸ List.mem_cons_self)
    | cons b tail' => exact single call answer tail' is (by rw [(List.cons.inj was).1])
  | case3 => exact (calls_none refits).2 slot _

theorem errorsOn_refits (mtu : Nat) (slot : Usize) {more : List UdpEv} (refits : ∀ e ∈ more, IsRefit e) :
    errorsOn mtu slot more = [] :=
  List.filterMap_eq_nil_iff.mpr fun e here => by cases refits e here <;> rfl

/-- The items of `passed`, which crossed UDP's upper side in one call. -/
abbrev itemsOf (passed : List UdpPullHistoryItem) : List UdpItem := (passed.map PublicUdpHistoryItem.layerEvent).map .ordinary

theorem itemsOf_read (passed : List UdpPullHistoryItem) : ordinaryIn (itemsOf passed) = passed.map PublicUdpHistoryItem.layerEvent ∧
    passedIn (itemsOf passed) = passed.map PublicUdpHistoryItem.layerEvent := by
  constructor <;> simp [ordinaryIn, passedIn, List.filterMap_map, Function.comp_def]

/-- After refits the items say of each slot what they said before. -/
theorem append_refits {more : List UdpPullHistoryItem} (refits : ∀ e ∈ more.map PublicUdpHistoryItem.layerEvent, IsRefit e)
    (slot : Usize) :
    boundAt slot (udpCalls (ordinaryIn (items ++ itemsOf more))) = boundAt slot (udpCalls (ordinaryIn items)) ∧
      permittedAt slot (ordinaryIn (items ++ itemsOf more)) false = permittedAt slot (ordinaryIn items) false := by
  rw [ordinaryIn_append, (itemsOf_read more).1, udpCalls_append_refits _ refits, permittedAt_append_refits _ _ refits]
  exact ⟨rfl, rfl⟩

theorem udpCalls_refit_items {more : List UdpPullHistoryItem}
    (refits : ∀ e ∈ more.map PublicUdpHistoryItem.layerEvent, IsRefit e) :
    udpCalls (ordinaryIn (itemsOf more)) = [] := (itemsOf_read more).1 ▸ udpCalls_append_refits [] refits

theorem errorsOn_refit_items {more : List UdpPullHistoryItem} (refits : ∀ e ∈ more.map PublicUdpHistoryItem.layerEvent, IsRefit e)
    (mtu : Nat) (slot : Usize) : errorsOn mtu slot (passedIn (itemsOf more)) = [] :=
  (itemsOf_read more).2 ▸ errorsOn_refits mtu slot refits

/-- The refits of a record. -/
theorem _root_.StackGlue.Poll.UdpRefits.isRefit {tells : Nat → Nat → Prop} {run : List RetainedUdpEvent}
    {passed : List UdpPullHistoryItem} (refits : UdpRefits tells run passed) :
    ∀ e ∈ passed.map PublicUdpHistoryItem.layerEvent, IsRefit e := by
  intro e here
  obtain ⟨item, inside, rfl⟩ := List.mem_map.mp here
  obtain ⟨slot, octets, -, rfl⟩ | rfl := refits.items item inside
  · exact .asked slot octets
  · exact .told true

end StackAccept
