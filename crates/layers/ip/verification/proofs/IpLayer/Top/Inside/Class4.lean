import IpLayer.Top.Admission.Class4
import IpLayer.Top.Inside.Held4

/-! # The class of an IPv4 datagram that stays inside the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- To an address of its own the host takes every datagram that the host holding it alone takes, its own source or not. -/
theorem addressed4_inside {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {mtu : Usize}
    (reads : IpAdmissionReads mem host view)
    (valid : ConfigOk { view.config with mtu, any_ip := false } view.addresses4 e6 g4 g6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    {w : List UInt8} (long : 20 ≤ w.length) {s d : U32} (source : s.val = v4Src w) (destination : d.val = v4Dst w)
    (own : IsLocal4 view.addresses4 d ∨ view.takes4 d = true ∧ bcast4 view.addresses4 d = false) :
    let there := Addressed4 (hostOf (ownSources view.config) (heldInside4 view.addresses4 d) e6 g4 g6) w .unicast
    (there ∧ v4.Host.addressed4_from mem host s d .Unicast true = ok .Ours) ∨
      (¬ there ∧ v4.Host.addressed4_from mem host s d .Unicast true = ok .Not) := by
  have unicast (takes : view.takes4 d = true) : unicastSource4 d = true := by
    simp only [IpAdmissionView.takes4, Bool.and_eq_true] at takes; exact takes.1.2
  obtain ⟨named, -⟩ := addressed4_iff_spec _ _ e6 g4 g6
    (configOk_heldInside4 valid (own.imp_right fun ⟨takes, quiet⟩ => ⟨unicast takes, quiet⟩)) w long s d source destination
    .Unicast
  change _ ↔ Addressed4 (hostOf (ownSources view.config) (heldInside4 view.addresses4 d) e6 g4 g6) w .unicast at named
  rw [show (ownSources { view.config with mtu, any_ip := false }).loopback = true from rfl, srcBad4_heldInside4,
    ite_eq_left isLocal4_heldInside4] at named
  intro there
  rw [addressed4_from_any_ip (timeout := view.config.reassembly_timeout_ms) reads valid groupsLen groups]
  by_cases bad : SrcBad4 view.addresses4 true s d
  · rw [ite_eq_left bad] at named ⊢
    exact .inr ⟨fun yes => named.mpr yes rfl, rfl⟩
  rw [ite_eq_right bad] at named ⊢
  refine .inl ⟨named.mp nofun, ?_⟩
  by_cases held : IsLocal4 view.addresses4 d
  · rw [ite_eq_left held]; rfl
  obtain ⟨takes, quiet⟩ := own.resolve_left held
  have plain := unicast takes
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at plain
  obtain ⟨⟨⟨notZero, -⟩, low⟩, -⟩ := plain
  have noBroadcast : ¬ IsBcast4 view.addresses4 d := by
    simp only [bcast4, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false, decide_eq_true_eq] at quiet
    rintro (all | zero | ⟨e, inside, is⟩)
    · exact quiet.1 all
    · exact notZero (by rw [zero]; rfl)
    · exact quiet.2 e inside is
  have noGroup : ¬ IsGroup4 g4 d := by
    rintro (all | member)
    · omega
    · have := (valid.groups4_ok d member).1; omega
  simp [held, noBroadcast, noGroup, takes]

end IpLayerTop
