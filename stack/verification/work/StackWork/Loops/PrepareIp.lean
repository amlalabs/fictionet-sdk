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

private abbrev ipMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

private abbrev prepare := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare ipMem
private abbrev unsent := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent ipMem
private abbrev header := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem
private abbrev want := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem

theorem tx.Stack.prepare_ip_loop_valid_work
    (now : U64) (link : ArrayLink) (ip : StackDriven.IpState)
    (result : Option tx.IpStep) (done : Bool) (valid : StackDriven.IpState → Prop)
    (rank : StackDriven.IpState → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, valid ip → Bounded (prepare ip now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent ip now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d, valid ip →
      (prepare ip now).run = ok ((some unit, ip1), c) →
      (unsent ip1 now why).run = ok (ip2, d) →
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

theorem tx.Stack.prepare_ip_loop_work
    (now : U64) (link : ArrayLink) (ip : StackDriven.IpState)
    (result : Option tx.IpStep) (done : Bool) (rank : StackDriven.IpState → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare ip now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent ip now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d,
      (prepare ip now).run = ok ((some unit, ip1), c) →
      (unsent ip1 now why).run = ok (ip2, d) → rank ip2 < rank ip) :
    Bounded (tx.Stack.prepare_ip_loop now link ip result done)
      ((rank ip + 1) * (1 + P + H + W + U)) :=
  tx.Stack.prepare_ip_loop_valid_work now link ip result done (fun _ => True) rank
    P H W U (fun ip _ => prepareCost ip) headerCost wantCost unsentCost
    (fun a h b c f n m _ x y => ⟨trivial, decreases a h b c f n m x y⟩) trivial

theorem tx.Stack.prepare_ip_work (self : Stack) (rank : StackDriven.IpState → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare ip self.last_now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link self.last_now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent ip self.last_now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d,
      (prepare ip self.last_now).run = ok ((some unit, ip1), c) →
      (unsent ip1 self.last_now why).run = ok (ip2, d) →
      rank ip2 < rank ip) :
    Bounded (tx.Stack.prepare_ip self)
      (1 + ((rank self.ip + 1) * (1 + P + H + W + U) + Stack.sync_link_due.cost)) := by
  unfold tx.Stack.prepare_ip
  have loop := tx.Stack.prepare_ip_loop_work self.last_now self.link self.ip none false rank
    P H W U prepareCost headerCost wantCost unsentCost decreases
  bound_done

abbrev RelatedIp (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (ip : StackDriven.IpState) : Prop :=
  ∃ l h, IpLayerTop.IpRelCore ipMem config e4 e6 g4 g6 ct ip l h

/-- The related successor of a completed prepare and unsent pair retains the
    IP invariant and decreases the already established burst measure. -/
theorem related_ip_decreases (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (half : config.reassembly_timeout_ms.val ≤ U64.max / 2) (now : U64)
    (ip : StackDriven.IpState) (unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (ip1 ip2 : StackDriven.IpState) (why : fictionet_interface_datagrams.SendRefusal)
    (c d : Nat) (holds : RelatedIp config e4 e6 g4 g6 ct ip)
    (prep : (prepare ip now).run = ok ((some unit, ip1), c))
    (sent : (unsent ip1 now why).run = ok (ip2, d)) :
    RelatedIp config e4 e6 g4 g6 ct ip2 ∧
      IpLayerExpire.ipBurst ipMem ip2 < IpLayerExpire.ipBurst ipMem ip := by
  have nativePrep := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp
      (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare.down ipMem ip now))
    ((some unit, ip1), c) prep
  have nativeUnsent := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp
      (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.down ipMem ip1 now why))
    (ip2, d) sent
  obtain ⟨l, h, rel⟩ := holds
  have dec : IpLayerExpire.ipBurst ipMem ip2 < IpLayerExpire.ipBurst ipMem ip := by
    obtain ⟨q, hrq⟩ := rel
    exact IpLayerNoHangs.unsent_burst_lt ipMem hrq nativePrep nativeUnsent
  have meets := IpLayerTop.ip_meets_rfc_aux ipMem config e4 e6 g4 g6 (ct := ct) half
  obtain ⟨o, s, es, run, _, _, after, _⟩ := meets.prepare now rel
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare ipMem ip now = ok (o, s) at run
  rw [nativePrep] at run
  rcases Library.ok_pair_inj run with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, step, _⟩ := after unit rfl
  obtain ⟨s', es', run', next, _, _⟩ := step why
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent ipMem ip1 now why = ok s' at run'
  rw [nativeUnsent] at run'
  have e := Library.ok_inj run'
  subst s'
  exact ⟨⟨_, _, next⟩, dec⟩

theorem tx.Stack.prepare_ip_related_loop_work (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (half : config.reassembly_timeout_ms.val ≤ U64.max / 2)
    (now : U64) (link : ArrayLink) (ip : StackDriven.IpState)
    (result : Option tx.IpStep) (done : Bool) (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare ip now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent ip now why) U)
    (holds : RelatedIp config e4 e6 g4 g6 ct ip) :
    Bounded (tx.Stack.prepare_ip_loop now link ip result done)
      ((IpLayerExpire.ipBurst ipMem ip + 1) * (1 + P + H + W + U)) :=
  tx.Stack.prepare_ip_loop_valid_work now link ip result done
    (RelatedIp config e4 e6 g4 g6 ct) (IpLayerExpire.ipBurst ipMem)
    P H W U (fun ip _ => prepareCost ip) headerCost wantCost unsentCost
    (related_ip_decreases config e4 e6 g4 g6 ct half now) holds

theorem tx.Stack.prepare_ip_related_work (self : Stack) (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (half : config.reassembly_timeout_ms.val ≤ U64.max / 2) (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare ip self.last_now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link self.last_now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent ip self.last_now why) U)
    (holds : RelatedIp config e4 e6 g4 g6 ct self.ip) :
    Bounded (tx.Stack.prepare_ip self)
      (1 + ((IpLayerExpire.ipBurst ipMem self.ip + 1) * (1 + P + H + W + U) +
        Stack.sync_link_due.cost)) := by
  unfold tx.Stack.prepare_ip
  have loop := tx.Stack.prepare_ip_related_loop_work config e4 e6 g4 g6 ct half
    self.last_now self.link self.ip none false P H W U
    prepareCost headerCost wantCost unsentCost holds
  bound_done

end fictionet_stack.Counted
