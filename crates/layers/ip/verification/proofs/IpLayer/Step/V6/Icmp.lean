import IpLayer.Lemmas.GivenBack
import IpLayer.Top.Form.HandBack
import IpLayer.Lemmas.Id4.SixOwes
import IpLayer.Lemmas.V6.Send.V6Refused
import IpLayer.Top.Form.TakenSelf

/-! # The ICMPv6 error about a datagram a transport hands back, on a host without static routes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `v6_refused_routed`, the error owed or lost. -/
theorem v6_given_back {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (inv : IpInv mem c e4 e6 g4 g6 s q) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (accepted : ∃ protocol position, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) protocol position) :
    ∃ h' es q', v6.refused mem s.host s.host.now cast p why = ok h' ∧
      GivenBack mem c e4 e6 g4 g6 s q s.host.now.val (wire p.val) (IpLayerV4.castOf cast) (handBackOf why) h' es q' := by
  obtain ⟨_, _, accepted⟩ := accepted
  rw [← hostConfigTaking_none (hostOf c e4 e6 g4 g6)] at accepted
  obtain ⟨h', ring, left, drops, ⟨owe, back⟩ | ⟨no, lost⟩⟩ :=
    v6_refused_routed (.of_ipInv inv) (fun some_ => absurd rfl some_) rfl cast p why (taken := {}) nofun accepted
  · have step := back.step
    rw [hostConfigTaking_none] at step
    replace step := (takenStep_self (by nofun)).mp step
    have same : hostIds h' = hostIds s.host := hostIds_same back.core.ident4 back.core.now_eq
    refine ⟨h', _, _, back.run, {
      events := ⟨drops, _, rfl, .six owe⟩, inv := back.toOwing6.ipInv (back.prefix_.ip_inv inv) rfl
      clock := back.core.now_eq, ids := fun i idle => ?_, reasm := ?_ }⟩
    · rw [same]
      cases why <;> exact (IdsRun.queue_drops back.prefix_.runs).snoc (.inl step) (.six step trivial idle)
    · cases owe <;> (change left.reasm = q.reasm; rw [back.prefix_.state])
  · obtain ⟨len, short, lost'⟩ := lost.lost
    exact ⟨h', _, _, lost.run, lost'.given_back (by simpa [wire_length] using short) inv _ _⟩

end IpLayerV6
