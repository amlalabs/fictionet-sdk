import FictionetStackCounted.Stack_configure_loop0
import LinkLayer.Inv.State.Memory
import StackWork.Loops.AddressScan
import LinkWork.ReportQuery
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # The address request traversal

The per-address request bound is supplied by the link layer. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

theorem Stack.configure_loop3_valid_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : ArrayLink) (at_ : Usize)
    (valid : ArrayLink → Prop) (requestWork : Nat)
    (requestCost : ∀ (link : ArrayLink) (address : U128), valid link → Bounded
      (fictionet_layer_link.Counted.discovery.Link.request Mem link now
        (fictionet_interface_packets.AddressRequest.Install address false none none)) requestWork)
    (preserves : ∀ (link : ArrayLink) (address : U128) (next : ArrayLink) (c : Nat),
      valid link →
      (fictionet_layer_link.Counted.discovery.Link.request Mem link now
        (.Install address false none none)).run = ok (next, c) → valid next)
    (holds : valid link) :
    Bounded (Stack.configure_loop3 addrs now limit link at_)
      ((limit.val - at_.val) * (9 + requestWork)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing link at_ with
  | _ k ih =>
    subst hk
    rw [Stack.configure_loop3]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ link, valid link → Bounded (Stack.configure_loop3 addrs now limit link nxt)
          ((limit.val - nxt.val) * (9 + requestWork)) :=
        fun link held => ih _ (by scalar_tac) link nxt held rfl
      clear ih
      have remaining : limit.val - at_.val = (limit.val - nxt.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      rw [show (limit.val - nxt.val) * (9 + requestWork) + (9 + requestWork) =
        1 + (8 + (requestWork + (limit.val - nxt.val) * (9 + requestWork))) by omega]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro cidr _
      apply Bounded.bind
        (fictionet_layer_link.Counted.nd.Nd.own_place_configured_work link.nd cidr.address)
      intro place
      apply Bounded.bind_dep (K₁ := requestWork)
        (Bounded.ite_same (fun _ => requestCost link cidr.address holds)
          (fun _ => Bounded.pure_le link requestWork))
      intro next c run
      have held : valid next := by
        split at run
        · exact preserves link cidr.address next c holds run
        · obtain ⟨eq, _⟩ := run_pure_value_ok run
          exact eq ▸ holds
      apply Bounded.bind_lift
      intro index read
      rw [hnxt] at read
      have eq := Library.ok_inj read
      subst index
      exact IH next held
    · bound_done

theorem Stack.configure_loop3_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : ArrayLink) (at_ : Usize) (requestWork : Nat)
    (requestCost : ∀ (link : ArrayLink) (address : U128), Bounded
      (fictionet_layer_link.Counted.discovery.Link.request Mem link now
        (fictionet_interface_packets.AddressRequest.Install address false none none)) requestWork) :
    Bounded (Stack.configure_loop3 addrs now limit link at_)
      ((limit.val - at_.val) * (9 + requestWork)) :=
  Stack.configure_loop3_valid_work addrs now limit link at_ (fun _ => True) requestWork
    (fun link address _ => requestCost link address) (fun _ _ _ _ _ _ => True.intro) True.intro

theorem Stack.configure_loop0_work
    (link : ArrayLink) (withdrawWork : Nat)
    (withdrawCost : ∀ (link : ArrayLink) (address : U32), Bounded
      (fictionet_layer_link.Counted.Link.address4 Mem link
        (fictionet_interface_packets.Address4Request.Withdraw address)) withdrawWork)
    (decreases : ∀ (link : ArrayLink) (address : U32) (next : ArrayLink) (c : Nat),
      link.addresses_len.val > 0 →
      Array.index_usize link.addresses 0#usize = ok address →
      (fictionet_layer_link.Counted.Link.address4 Mem link
        (fictionet_interface_packets.Address4Request.Withdraw address)).run = ok (next, c) →
      next.addresses_len.val < link.addresses_len.val) :
    Bounded (Stack.configure_loop0 link)
      (link.addresses_len.val * (1 + withdrawWork)) := by
  generalize hk : link.addresses_len.val = k
  induction k using Nat.strong_induction_on generalizing link with
  | _ k ih =>
    subst hk
    rw [Stack.configure_loop0]
    bound_ite
    · rename_i hpos
      have hp : 0 < link.addresses_len.val := by scalar_tac
      have remain : link.addresses_len.val = (link.addresses_len.val - 1) + 1 := by omega
      have costEq : link.addresses_len.val * (1 + withdrawWork) =
          1 + (withdrawWork + (link.addresses_len.val - 1) * (1 + withdrawWork)) := by
        calc
          _ = ((link.addresses_len.val - 1) + 1) * (1 + withdrawWork) := congrArg (fun n => n * (1 + withdrawWork)) remain
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [costEq]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro address held
      apply Bounded.bind_dep (withdrawCost link address)
      intro next c run
      have dec := decreases link address next c hp held run
      apply (ih next.addresses_len.val dec next rfl).mono
      exact Nat.mul_le_mul_right _ (by omega)
    · bound_done

theorem Stack.configure_loop2_work
    (addrs : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (limit : Usize) (link : ArrayLink) (at_ : Usize)
    (valid : ArrayLink → Prop) (requestWork : Nat)
    (withdrawCost : ∀ (link : ArrayLink) (address : U128), valid link → Bounded
      (fictionet_layer_link.Counted.discovery.Link.request Mem link now
        (fictionet_interface_packets.AddressRequest.Withdraw address)) requestWork)
    (decreases : ∀ (link : ArrayLink) (at_ : Usize) (own : fictionet_layer_link.nd.Own)
      (next : ArrayLink) (c : Nat), valid link →
      at_.val < link.nd.own_len.val →
      Array.index_usize link.nd.own at_ = ok own →
      (fictionet_layer_link.Counted.discovery.Link.request Mem link now
        (fictionet_interface_packets.AddressRequest.Withdraw own.address)).run = ok (next, c) →
      valid next ∧ next.nd.own_len.val < link.nd.own_len.val) (holds : valid link) :
    Bounded (Stack.configure_loop2 addrs now limit link at_)
      ((link.nd.own_len.val - at_.val) * (3 + limit.val + requestWork)) := by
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
      have costEq : (link.nd.own_len.val - at_.val) * (3 + limit.val + requestWork) =
          1 + ((2 + limit.val) + (requestWork +
            (link.nd.own_len.val - at_.val - 1) * (3 + limit.val + requestWork))) := by
        calc
          _ = ((link.nd.own_len.val - at_.val - 1) + 1) * (3 + limit.val + requestWork) :=
            congrArg (fun n => n * (3 + limit.val + requestWork)) remain
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [costEq]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro own held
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
        have le := Nat.mul_le_mul_right (3 + limit.val + requestWork)
          (show link.nd.own_len.val - expected.val ≤ link.nd.own_len.val - at_.val - 1 by omega)
        omega
      · apply Bounded.bind_dep (withdrawCost link own.address holds)
        intro next c run
        obtain ⟨heldNext, dec0⟩ := decreases link at_ own next c holds hp held run
        have dec : next.nd.own_len.val - at_.val < link.nd.own_len.val - at_.val := by omega
        apply (ih _ dec next at_ heldNext rfl).mono
        exact Nat.mul_le_mul_right _ (by omega)
    · bound_done

end fictionet_stack.Counted
