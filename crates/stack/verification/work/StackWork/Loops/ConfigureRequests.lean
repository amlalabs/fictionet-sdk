import StackProofs.Acceptance.OnMemory
import FictionetStackCounted.Stack_configure_loop0
import LinkLayer.Top.Reading
import StackWork.Loops.AddressScan
import LinkWork.ReportQuery
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Stack.ConfigureLoops

/-! # The address request traversal

The per-address request bound is supplied by the link layer. -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

/-- An IPv6 address request leaves the number of places of the Neighbor Cache. -/
theorem request_places {link next : lm.State} {now : U64} {request : fictionet_interface_packets.AddressRequest}
    (run : ∃ cost, (fictionet_layer_link.Counted.discovery.Link.request lm.mem link now request).run = ok (next, cost)) :
    next.nd.cache.val.length = link.nd.cache.val.length := by
  have later := LinkLayerTop.Later.request
    ((fictionet_layer_link.Counted.discovery.Link.request.erase lm.mem link now request next).mpr run)
  rw [← LinkLayerTop.neighbours6_reads, ← LinkLayerTop.neighbours6_reads, later.1]

/-- Withdrawing the held IPv4 addresses `addrs` leaves out, from `at_`. -/
theorem Stack.configure_loop0_work {im : IpMemory}
    (addrs : Array fictionet_layer_ip.Cidr4 8#usize) (limit : Usize) (link : lm.State) (at_ : Usize)
    (valid : lm.State → Prop) (requestWork : Nat)
    (withdrawCost : ∀ (link : lm.State) (address : U32), valid link → Bounded
      (fictionet_layer_link.Counted.Link.address4 lm.mem link
        (fictionet_interface_packets.Address4Request.Withdraw address)) requestWork)
    (decreases : ∀ (link : lm.State) (at_ : Usize) (address : U32)
      (next : lm.State) (c : Nat), valid link →
      at_.val < link.addresses_len.val →
      Array.index_usize link.addresses at_ = ok address →
      (fictionet_layer_link.Counted.Link.address4 lm.mem link
        (fictionet_interface_packets.Address4Request.Withdraw address)).run = ok (next, c) →
      valid next ∧ next.addresses_len.val < link.addresses_len.val) (holds : valid link) :
    Bounded (Stack.configure_loop0 lm.mem im.mem addrs limit link at_)
      ((link.addresses_len.val - at_.val) * (4 + limit.val + requestWork)) := by
  generalize hk : link.addresses_len.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing link at_ with
  | _ k ih =>
    subst hk
    rw [Stack.configure_loop0]
    bound_ite
    · rename_i hlt
      have hp : at_.val < link.addresses_len.val := by scalar_tac
      have remain : link.addresses_len.val - at_.val =
          (link.addresses_len.val - at_.val - 1) + 1 := by omega
      have costEq : (link.addresses_len.val - at_.val) * (4 + limit.val + requestWork) =
          1 + (1 + ((2 + limit.val) + (requestWork +
            (link.addresses_len.val - at_.val - 1) * (4 + limit.val + requestWork)))) := by
        calc
          _ = ((link.addresses_len.val - at_.val - 1) + 1) * (4 + limit.val + requestWork) :=
            congrArg (fun n => n * (4 + limit.val + requestWork)) remain
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [costEq]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro rows read
      obtain rfl : link.addresses.to_slice = rows := Library.ok_inj read
      apply Bounded.bind_lift
      intro address held
      rw [StackEffect.read_place] at held
      apply Bounded.bind (contains_addr4_work addrs limit address)
      intro present
      bound_ite
      · apply Bounded.bind_lift
        intro nxt hnxt
        obtain ⟨expected, addRun, nextVal⟩ := Loop.loopIndex_next at_ link.addresses_len hp
        rw [addRun] at hnxt
        have e := Result.ok_injective hnxt
        subst nxt
        have dec : link.addresses_len.val - expected.val < link.addresses_len.val - at_.val := by omega
        apply (ih _ dec link expected holds rfl).mono
        have le := Nat.mul_le_mul_right (4 + limit.val + requestWork)
          (show link.addresses_len.val - expected.val ≤ link.addresses_len.val - at_.val - 1 by omega)
        omega
      · apply Bounded.bind_dep (withdrawCost link address holds)
        intro next c run
        obtain ⟨heldNext, dec0⟩ := decreases link at_ address next c holds hp held run
        have dec : next.addresses_len.val - at_.val < link.addresses_len.val - at_.val := by omega
        apply (ih _ dec next at_ heldNext rfl).mono
        exact Nat.mul_le_mul_right _ (by omega)
    · bound_done

/-- Withdrawing the held IPv6 addresses `addrs` leaves out, from `at_`. -/
theorem Stack.configure_loop2_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : lm.State) (at_ : Usize)
    (valid : lm.State → Prop) (requestWork : Nat)
    (withdrawCost : ∀ (link : lm.State) (address : U128), valid link → Bounded
      (fictionet_layer_link.Counted.discovery.Link.request lm.mem link now
        (fictionet_interface_packets.AddressRequest.Withdraw address)) requestWork)
    (decreases : ∀ (link : lm.State) (at_ : Usize) (own : fictionet_layer_link.nd.Own)
      (next : lm.State) (c : Nat), valid link →
      at_.val < link.nd.own_len.val →
      Array.index_usize link.nd.own at_ = ok own →
      (fictionet_layer_link.Counted.discovery.Link.request lm.mem link now
        (fictionet_interface_packets.AddressRequest.Withdraw own.address)).run = ok (next, c) →
      valid next ∧ next.nd.own_len.val < link.nd.own_len.val) (holds : valid link) :
    Bounded (Stack.configure_loop2 lm.mem addrs now limit link at_)
      ((link.nd.own_len.val - at_.val) * (4 + limit.val + requestWork)) := by
  generalize hk : link.nd.own_len.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing link at_ with
  | _ k ih =>
    subst hk
    rw [Stack.configure_loop2]
    bound_ite
    · rename_i hlt
      have hp : at_.val < link.nd.own_len.val := by scalar_tac
      have remain : link.nd.own_len.val - at_.val =
          (link.nd.own_len.val - at_.val - 1) + 1 := by omega
      have costEq : (link.nd.own_len.val - at_.val) * (4 + limit.val + requestWork) =
          1 + (1 + ((2 + limit.val) + (requestWork +
            (link.nd.own_len.val - at_.val - 1) * (4 + limit.val + requestWork)))) := by
        calc
          _ = ((link.nd.own_len.val - at_.val - 1) + 1) * (4 + limit.val + requestWork) :=
            congrArg (fun n => n * (4 + limit.val + requestWork)) remain
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [costEq]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro rows read
      obtain rfl : link.nd.own.to_slice = rows := Library.ok_inj read
      apply Bounded.bind_lift
      intro own held
      rw [StackEffect.read_place] at held
      apply Bounded.bind (contains_addr6_work addrs limit own.address)
      intro present
      bound_ite
      · apply Bounded.bind_lift
        intro nxt hnxt
        obtain ⟨expected, addRun, nextVal⟩ := Loop.loopIndex_next at_ link.nd.own_len hp
        rw [addRun] at hnxt
        have e := Result.ok_injective hnxt
        subst nxt
        have dec : link.nd.own_len.val - expected.val < link.nd.own_len.val - at_.val := by omega
        apply (ih _ dec link expected holds rfl).mono
        have le := Nat.mul_le_mul_right (4 + limit.val + requestWork)
          (show link.nd.own_len.val - expected.val ≤ link.nd.own_len.val - at_.val - 1 by omega)
        omega
      · apply Bounded.bind_dep (withdrawCost link own.address holds)
        intro next c run
        obtain ⟨heldNext, dec0⟩ := decreases link at_ own next c holds hp held run
        have dec : next.nd.own_len.val - at_.val < link.nd.own_len.val - at_.val := by omega
        apply (ih _ dec next at_ heldNext rfl).mono
        exact Nat.mul_le_mul_right _ (by omega)
    · bound_done

/-- Installing the addresses of `addrs` from `at_`: each round reads the
address's place and requests an installation only when it has none, so
`requestWork` is asked only of links without the address. -/
theorem Stack.configure_loop3_valid_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : lm.State) (at_ : Usize)
    (valid : lm.State → Prop) (requestWork : Nat)
    (requestCost : ∀ (link : lm.State) (address : U128), valid link →
      fictionet_layer_link.nd.Nd.own_place lm.mem link.nd address = ok link.nd.own_len → Bounded
      (fictionet_layer_link.Counted.discovery.Link.request lm.mem link now
        (fictionet_interface_packets.AddressRequest.Install address false none none)) requestWork)
    (preserves : ∀ (link : lm.State) (address : U128) (next : lm.State) (c : Nat),
      valid link →
      (fictionet_layer_link.Counted.discovery.Link.request lm.mem link now
        (.Install address false none none)).run = ok (next, c) → valid next)
    (holds : valid link) :
    Bounded (Stack.configure_loop3 lm.mem addrs now limit link at_)
      ((limit.val - at_.val) * (9 + requestWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing link at_ with
  | _ k ih =>
    subst hk
    rw [Stack.configure_loop3]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ link, valid link → Bounded (Stack.configure_loop3 lm.mem addrs now limit link nxt)
          ((limit.val - nxt.val) * (9 + requestWork)) :=
        fun link held => ih _ (by scalar_tac) link nxt held rfl
      clear ih
      rw [Counted.mul_step (9 + requestWork) hnxtv (by scalar_tac : at_.val < limit.val),
        show (limit.val - nxt.val) * (9 + requestWork) + (9 + requestWork) =
          1 + (8 + (requestWork + (limit.val - nxt.val) * (9 + requestWork))) by omega]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro cidr _
      apply Bounded.bind_dep
        (fictionet_layer_link.Counted.nd.Nd.own_place_configured_work link.nd cidr.address)
      intro place c0 placeRun
      have placeNative :=
        (fictionet_layer_link.Counted.nd.Nd.own_place.erase lm.mem link.nd cidr.address place).mpr
          ⟨c0, placeRun⟩
      apply Bounded.bind_dep (K₁ := requestWork)
      · apply Bounded.ite_same
        · intro absent
          exact requestCost link cidr.address holds (by rw [placeNative, absent])
        · intro _
          exact Bounded.pure_le _ _
      · intro next c run
        have heldNext : valid next := by
          split at run
          · exact preserves link cidr.address next c holds run
          · obtain ⟨same, _⟩ := run_pure_value_ok run
            rw [same]
            exact holds
        apply Bounded.bind_lift
        intro index read
        rw [hnxt] at read
        have eq := Library.ok_inj read
        subst index
        exact IH next heldNext
    · bound_done

theorem Stack.configure_loop3_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : lm.State) (at_ : Usize) (requestWork : Nat)
    (requestCost : ∀ (link : lm.State) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request lm.mem link now
        (fictionet_interface_packets.AddressRequest.Install address false none none)) requestWork) :
    Bounded (Stack.configure_loop3 lm.mem addrs now limit link at_)
      ((limit.val - at_.val) * (9 + requestWork)) :=
  Stack.configure_loop3_valid_work addrs now limit link at_ (fun _ => True) requestWork
    (fun link address _ _ => requestCost link address) (fun _ _ _ _ _ _ => True.intro) True.intro

end fictionet_stack.Counted
