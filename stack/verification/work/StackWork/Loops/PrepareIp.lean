import FictionetStackCounted.tx_Stack_prepare_ip_loop
import StackProofs.Top.Driven.Call
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import IpLayer.Top.Rfc.IpMeetsRfcAux
import IpLayer.Step.NoHangs.Burst

/-! # Work composition for preparing IP output -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem (RA MB : Usize) :=
  StackEffect.stackMem RA MB

private abbrev prepare (RA MB : Usize) := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem RA MB)
private abbrev unsent (RA MB : Usize) := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem RA MB)
private abbrev header := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem
private abbrev want := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem

theorem tx.Stack.prepare_ip_loop_valid_work {RA MB : Usize}
    (now : U64) (link : ArrayLink) (ip : StackDriven.IpState RA MB)
    (result : Option tx.IpStep) (done : Bool) (valid : StackDriven.IpState RA MB → Prop)
    (rank : StackDriven.IpState RA MB → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, valid ip → Bounded (prepare RA MB ip now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent RA MB ip now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d, valid ip →
      (prepare RA MB ip now).run = ok ((some unit, ip1), c) →
      (unsent RA MB ip1 now why).run = ok (ip2, d) →
      valid ip2 ∧ rank ip2 < rank ip) (holds : valid ip) :
    Bounded (tx.Stack.prepare_ip_loop now link ip result done)
      ((rank ip + 1) * (1 + P + H + W + U)) := by
  generalize hk : rank ip = k
  induction k using Nat.strong_induction_on generalizing link ip result done with
  | _ k ih =>
    subst hk
    rw [tx.Stack.prepare_ip_loop]
    bound_ite
    · bound_done
    · let R := 1 + P + H + W + U
      have eq : (rank ip + 1) * R = 1 + (P + (H + (W + (U + rank ip * R)))) := by
        rw [Nat.add_mul, Nat.one_mul]
        dsimp only [R]
        omega
      change Bounded _ ((rank ip + 1) * R)
      rw [eq]
      apply Bounded.bind_tick
      apply Bounded.bind_dep (prepareCost ip holds)
      intro pair c run
      rcases pair with ⟨o, ip1⟩
      cases o with
      | none =>
        change Bounded (tx.Stack.prepare_ip_loop now link ip1 result true) _
        rw [tx.Stack.prepare_ip_loop]
        exact Bounded.pure_le _ _
      | some unit =>
        apply Bounded.bind (headerCost link unit.requested)
        intro sending
        cases sending with
        | Now hdr =>
          apply Bounded.bind_lift
          intro total _
          bound_ite <;> rw [tx.Stack.prepare_ip_loop] <;> exact Bounded.pure_le _ _
        | Later =>
          apply Bounded.bind (wantCost link unit.requested)
          intro next
          rw [tx.Stack.prepare_ip_loop]
          exact Bounded.pure_le _ _
        | Never why =>
          apply Bounded.mono (K := U + rank ip * R)
          · apply Bounded.bind_dep (K₂ := rank ip * R) (unsentCost ip1 why)
            intro ip2 d unsentRun
            obtain ⟨next, dec⟩ := decreases ip unit ip1 ip2 why c d holds run unsentRun
            apply (ih _ dec link ip2 result done next rfl).mono
            exact Nat.mul_le_mul_right _ (by omega)
          · omega

theorem tx.Stack.prepare_ip_loop_work {RA MB : Usize}
    (now : U64) (link : ArrayLink) (ip : StackDriven.IpState RA MB)
    (result : Option tx.IpStep) (done : Bool) (rank : StackDriven.IpState RA MB → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare RA MB ip now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent RA MB ip now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d,
      (prepare RA MB ip now).run = ok ((some unit, ip1), c) →
      (unsent RA MB ip1 now why).run = ok (ip2, d) → rank ip2 < rank ip) :
    Bounded (tx.Stack.prepare_ip_loop now link ip result done)
      ((rank ip + 1) * (1 + P + H + W + U)) :=
  tx.Stack.prepare_ip_loop_valid_work now link ip result done (fun _ => True) rank
    P H W U (fun ip _ => prepareCost ip) headerCost wantCost unsentCost
    (fun a h b c f n m _ x y => ⟨trivial, decreases a h b c f n m x y⟩) trivial

theorem tx.Stack.prepare_ip_work {RA MB : Usize} (self : Stack RA MB) (rank : StackDriven.IpState RA MB → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare RA MB ip self.last_now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link self.last_now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent RA MB ip self.last_now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d,
      (prepare RA MB ip self.last_now).run = ok ((some unit, ip1), c) →
      (unsent RA MB ip1 self.last_now why).run = ok (ip2, d) →
      rank ip2 < rank ip) :
    Bounded (tx.Stack.prepare_ip self)
      (1 + ((rank self.ip + 1) * (1 + P + H + W + U) + Stack.sync_link_due.cost)) := by
  unfold tx.Stack.prepare_ip
  have loop := tx.Stack.prepare_ip_loop_work self.last_now self.link self.ip none false rank
    P H W U prepareCost headerCost wantCost unsentCost decreases
  bound_done

abbrev RelatedIp (RA MB : Usize) (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (ip : StackDriven.IpState RA MB) : Prop :=
  ∃ l h, IpLayerTop.IpRelCore (ipMem RA MB) config e4 e6 g4 g6 ct ip l h

/-- The related successor of a completed prepare and unsent pair retains the
    IP invariant and decreases the already established burst measure. -/
theorem related_ip_decreases {RA MB : Usize} (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (half : config.reassembly_timeout_ms.val ≤ U64.max / 2) (now : U64)
    (ip : StackDriven.IpState RA MB) (unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (ip1 ip2 : StackDriven.IpState RA MB) (why : fictionet_interface_datagrams.SendRefusal)
    (c d : Nat) (holds : RelatedIp RA MB config e4 e6 g4 g6 ct ip)
    (prep : (prepare RA MB ip now).run = ok ((some unit, ip1), c))
    (sent : (unsent RA MB ip1 now why).run = ok (ip2, d)) :
    RelatedIp RA MB config e4 e6 g4 g6 ct ip2 ∧
      IpLayerExpire.ipBurst (ipMem RA MB) ip2 < IpLayerExpire.ipBurst (ipMem RA MB) ip := by
  have nativePrep := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp
      (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare.down (ipMem RA MB) ip now))
    ((some unit, ip1), c) prep
  have nativeUnsent := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp
      (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.down (ipMem RA MB) ip1 now why))
    (ip2, d) sent
  obtain ⟨l, h, rel⟩ := holds
  have dec : IpLayerExpire.ipBurst (ipMem RA MB) ip2 < IpLayerExpire.ipBurst (ipMem RA MB) ip := by
    obtain ⟨q, hrq⟩ := rel
    exact IpLayerNoHangs.unsent_burst_lt (ipMem RA MB) hrq nativePrep nativeUnsent
  have meets := IpLayerTop.ip_meets_rfc_aux (ipMem RA MB) config e4 e6 g4 g6 (ct := ct) half
  obtain ⟨o, s, es, run, _, _, after, _⟩ := meets.prepare now rel
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem RA MB) ip now = ok (o, s) at run
  rw [nativePrep] at run
  rcases Library.ok_pair_inj run with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, step, _⟩ := after unit rfl
  obtain ⟨s', es', run', next, _, _⟩ := step why
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem RA MB) ip1 now why = ok s' at run'
  rw [nativeUnsent] at run'
  have e := Library.ok_inj run'
  subst s'
  exact ⟨⟨_, _, next⟩, dec⟩

theorem tx.Stack.prepare_ip_related_loop_work {RA MB : Usize} (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (half : config.reassembly_timeout_ms.val ≤ U64.max / 2)
    (now : U64) (link : ArrayLink) (ip : StackDriven.IpState RA MB)
    (result : Option tx.IpStep) (done : Bool) (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare RA MB ip now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent RA MB ip now why) U)
    (holds : RelatedIp RA MB config e4 e6 g4 g6 ct ip) :
    Bounded (tx.Stack.prepare_ip_loop now link ip result done)
      ((IpLayerExpire.ipBurst (ipMem RA MB) ip + 1) * (1 + P + H + W + U)) :=
  tx.Stack.prepare_ip_loop_valid_work now link ip result done
    (RelatedIp RA MB config e4 e6 g4 g6 ct) (IpLayerExpire.ipBurst (ipMem RA MB))
    P H W U (fun ip _ => prepareCost ip) headerCost wantCost unsentCost
    (related_ip_decreases config e4 e6 g4 g6 ct half now) holds

theorem tx.Stack.prepare_ip_related_work {RA MB : Usize} (self : Stack RA MB) (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (half : config.reassembly_timeout_ms.val ≤ U64.max / 2) (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare RA MB ip self.last_now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link self.last_now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent RA MB ip self.last_now why) U)
    (holds : RelatedIp RA MB config e4 e6 g4 g6 ct self.ip) :
    Bounded (tx.Stack.prepare_ip self)
      (1 + ((IpLayerExpire.ipBurst (ipMem RA MB) self.ip + 1) * (1 + P + H + W + U) +
        Stack.sync_link_due.cost)) := by
  unfold tx.Stack.prepare_ip
  have loop := tx.Stack.prepare_ip_related_loop_work config e4 e6 g4 g6 ct half
    self.last_now self.link self.ip none false P H W U
    prepareCost headerCost wantCost unsentCost holds
  bound_done

end fictionet_stack.Counted
