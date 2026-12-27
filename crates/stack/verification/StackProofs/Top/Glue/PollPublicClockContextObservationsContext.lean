import FictionetStack
import CoreProofs.Lemmas.Loop.For
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Top.HostAddresses

/-! # What a caller reads from an interface and its context

`now`, `addressing`, `context`, `context_ref` and the context's device MTU
and directed broadcast, at any interface state. Every read answers
from the requested addressing and writes nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

/-- The IPv4 addresses the context holds. -/
def requested4 (a : iface.Addressing) : List Cidr4 := a.v4.val.take a.n4.val

/-- The IPv6 addresses the context holds. -/
def requested6 (a : iface.Addressing) : List Cidr6 := a.v6.val.take a.n6.val

private theorem context_mask4 (p : U8) :
    ∃ m, iface.context.mask4 p = ok m ∧ m.bv = IpLayerHost.maskOf p.val := by
  unfold iface.context.mask4 IpLayerHost.maskOf RfcFormIpReading.ipMask4
  by_cases large : p ≥ 32#u8
  · have big : 32 ≤ p.val := large
    exact ⟨_, ite_eq_left large, by rw [ite_eq_right (show p.val ≠ 0 by omega), ite_eq_left big]; rfl⟩
  · have small : ¬ p.val ≥ 32 := large
    rw [ite_eq_right large]
    by_cases zero : p = 0#u8
    · exact ⟨_, ite_eq_left zero, by rw [zero]; rfl⟩
    · have nonzero : p.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      rw [ite_eq_right zero, ite_eq_right nonzero, ite_eq_right small]
      apply Library.ok_of_spec
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨r, _, value⟩
      refine Eq.trans value ?_
      have : i1.val = 32 - p.val := by scalar_tac
      rw [this]; rfl

/-- The broadcast address of a network, written as the native code writes it. -/
private theorem directed_eq (c : Cidr4) :
    c.address.bv ||| ~~~ IpLayerHost.maskOf c.prefix.val = IpLayerHost.directed c := by
  unfold IpLayerHost.directed RfcFormIpReading.ipDirected IpLayerHost.maskOf
  ext i
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases c.address.bv[i] <;> cases (RfcFormIpReading.ipMask4 c.prefix.val)[i] <;> rfl

/-- The destination is the broadcast address of a network that has one. -/
def broadcastOf4 (destination : U32) (c : Cidr4) : Bool :=
  decide (c.prefix.val < 31 ∧ destination.bv = IpLayerHost.directed c)

/-- The same in numbers. -/
theorem broadcastOf4_reads (destination : U32) (c : Cidr4) :
    broadcastOf4 destination c = true ↔ IpLayerTop.BroadcastOf4 c destination.val := by
  rw [broadcastOf4, decide_eq_true_eq, IpLayerTop.broadcastOf4_iff]
  exact and_congr_right fun _ => ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

private theorem broadcast_loop (remote : U32) (addrs : Array Cidr4 8#usize) (limit : Usize) (fits : limit.val ≤ 8) :
    ∀ at_ : Usize, iface.context.Context.directed_broadcast_loop remote addrs limit at_ =
      ok (((addrs.val.take limit.val).drop at_.val).any (broadcastOf4 remote)) := by
  intro at_
  generalize distance : limit.val - at_.val = n
  induction n using Nat.strong_induction_on generalizing at_ with
  | _ n ih =>
  subst n
  rw [iface.context.Context.directed_broadcast_loop.eq_def]
  have size : addrs.val.length = 8 := addrs.property
  by_cases inRange : at_ < limit
  · have lt : at_.val < limit.val := inRange
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next at_ limit inRange
    have inList : at_.val < addrs.val.length := by omega
    obtain ⟨c, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec addrs at_ (by simpa using by omega))
    have split : (addrs.val.take limit.val).drop at_.val = c :: (addrs.val.take limit.val).drop next.val := by
      rw [nextVal, List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take, value]
    obtain ⟨m, maskRun, maskVal⟩ := context_mask4 c.prefix
    have step := ih _ (by omega) next rfl
    simp only [ite_eq_left inRange, read, Std.bind_ok, added, step, split, List.any_cons]
    have on : broadcastOf4 remote c = true ↔ c.prefix.val < 31 ∧ remote = c.address ||| ~~~ m := by
      refine decide_eq_true_iff.trans ?_
      rw [UScalar.eq_equiv_bv_eq, ← directed_eq, ← maskVal]; rfl
    by_cases small : c.prefix.val < 31
    · have small' : c.prefix < 31#u8 := small
      by_cases hit : remote = c.address ||| ~~~ m
      · have on := on.2 ⟨small, hit⟩
        rw [ite_eq_left small', maskRun, on]
        simp only [lift, Std.bind_ok, ite_eq_left hit, Bool.true_or]
      · have on : broadcastOf4 remote c = false := Bool.eq_false_iff.2 fun h => hit (on.1 h).2
        rw [ite_eq_left small', maskRun, on]
        simp only [lift, Std.bind_ok, ite_eq_right hit, Bool.false_or]
    · have small' : ¬ c.prefix < 31#u8 := small
      have on : broadcastOf4 remote c = false := Bool.eq_false_iff.2 fun h => small (on.1 h).1
      rw [ite_eq_right small', on, Bool.false_or]
  · have done : (addrs.val.take limit.val).drop at_.val = [] := by
      apply List.drop_eq_nil_of_le
      have : ¬ at_.val < limit.val := inRange
      rw [List.length_take]; omega
    rw [ite_eq_right inRange, done]; rfl

/-- `directed_broadcast` answers yes exactly for the broadcast address of a requested network. -/
theorem directed_broadcast_eq (cx : iface.context.Context) (remote : U32) :
    iface.context.Context.directed_broadcast cx remote =
      ok ((requested4 cx.addressing).any (broadcastOf4 remote)) := by
  unfold iface.context.Context.directed_broadcast requested4
  have size : (Slice.len (Array.to_slice cx.addressing.v4)).val = 8 := by simp [Slice.len, Array.to_slice]
  simp only [lift, Std.bind_ok]
  by_cases less : cx.addressing.n4 < Slice.len (Array.to_slice cx.addressing.v4)
  · have : cx.addressing.n4.val < 8 := size ▸ less
    rw [ite_eq_left less, Std.bind_ok, broadcast_loop _ _ _ (by omega)]; rfl
  · have : ¬ cx.addressing.n4.val < 8 := size ▸ less
    have whole : cx.addressing.v4.val.length = 8 := cx.addressing.v4.property
    rw [ite_eq_right less, Std.bind_ok, broadcast_loop _ _ _ (by omega), size,
      List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; rfl

/-- Every read a caller has of an interface and its context, at one state. -/
structure PublicContextReads {R MB : Usize} (s : iface.InterfaceOf R MB) : Prop where
  now : iface.InterfaceOf.now s = s.now
  addressing : iface.InterfaceOf.addressing s = ok s.cx.addressing
  contextRef : iface.InterfaceOf.context_ref s = ok s.cx
  /-- The borrow lends the context; given back as it was, the interface is as it was. -/
  context : ∃ back, iface.InterfaceOf.context s = ok (s.cx, back) ∧ back s.cx = s
  deviceMtu : iface.context.Context.device_ip_mtu s.cx = s.cx.device_ip_mtu
  broadcast : ∀ remote, iface.context.Context.directed_broadcast s.cx remote =
    ok ((requested4 s.cx.addressing).any (broadcastOf4 remote))

/-- The reads hold at every interface state. -/
theorem public_context_reads {R MB : Usize} (s : iface.InterfaceOf R MB) : PublicContextReads s where
  now := rfl
  addressing := rfl
  contextRef := rfl
  context := ⟨_, rfl, rfl⟩
  deviceMtu := rfl
  broadcast := directed_broadcast_eq s.cx

#print axioms directed_broadcast_eq
#print axioms public_context_reads

end StackGlue.Poll
