import IpLayer.Top.Inside.Event
import IpLayer.Top.Routed.Reads

/-! # The host knows which addresses are its own

`Host::takes_local` says of an address what the rules say of it (`IpEvolvedState.ToSelf`), at any time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

private theorem RoutedAt.itself4 (at_ : RoutedAt mem c₀ h s st) (octets : Std.Array U8 4#usize) (now : U64) :
    { hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host with stored := now }.takesLocal (.V4 octets) = true ↔
      st.ToSelf c₀ now.val (wire octets.val) := by
  rw [← u32_from_be_bytes_wire]
  set view : IpAdmissionView :=
    { hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host with stored := now } with viewIs
  unfold IpAdmissionView.takesLocal
  dsimp only
  generalize core.num.U32.from_be_bytes octets = d
  have held : view.holds4 d = true ↔ IsLocal4 h.addresses4 d := by
    simp only [viewIs, hostView, IpAdmissionView.holds4, IsLocal4, List.any_eq_true, decide_eq_true_eq]
    exact exists_congr fun e => and_congr_right fun _ => ⟨congrArg _, UScalar.eq_of_val_eq⟩
  have takes : st.takes4 now d = view.takes4 d :=
    IpEvolvedState.takes4_view (view := view) at_.anyIp.symm at_.addresses4.symm ((at_.inv.tried4 s.host).trans at_.routes4.symm) d
  have far : linkLocal4 (natBytes 4 d.val) = false ↔ d.val / 2 ^ 16 ≠ 43518 := by simp [linkLocal4_natBytes]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, held, ← far, ← takes]
  constructor
  · rintro (own | ⟨⟨off, far⟩, takes⟩)
    · exact .inl (at_.host ▸ (local4_hostOf_iff ..).mpr own)
    · exact .inr (.inr ⟨_, rfl, .inl ⟨d, rfl, takes, by rw [at_.host, hostOf_onNet4]; exact off, far⟩⟩)
  · intro self
    rcases at_.self4 self with own | ⟨clock, when_, one, off, far⟩
    · exact .inl own
    · obtain rfl : clock = now := UScalar.eq_of_val_eq when_
      exact .inr ⟨⟨off, far⟩, one⟩

private theorem RoutedAt.itself6 (at_ : RoutedAt mem c₀ h s st) (octets : Std.Array U8 16#usize) (now : U64) :
    { hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host with stored := now }.takesLocal (.V6 octets) = true ↔
      st.ToSelf c₀ now.val (wire octets.val) := by
  rw [← u128_from_be_bytes_wire]
  set view : IpAdmissionView :=
    { hostView h.config h.addresses4 h.addresses6 h.routes4 h.routes6 s.host with stored := now } with viewIs
  unfold IpAdmissionView.takesLocal
  dsimp only
  generalize core.num.U128.from_be_bytes octets = d
  have held : view.holds6 d = (st.hostConfig c₀).own6 (natBytes 16 d.val) := by
    rw [at_.host]
    exact hostView_holds6 (r4 := h.routes4) (r6 := h.routes6) (g4 := h.groups4) (g6 := h.groups6) s.host d
  have takes : st.takes6 now d = view.takes6 d :=
    IpEvolvedState.takes6_view (view := view) at_.anyIp.symm at_.inv.six.held
      at_.marked_duplicate
      ((at_.inv.tried6 s.host).trans at_.routes6.symm) d
  have off (one : view.takes6 d = true) : onLinkTo6 (st.hostConfig c₀) (natBytes 16 d.val) = false ↔
      d.val / 2 ^ 118 ≠ 1018 ∧ onNet6 view.addresses6.networks d = false := by
    have single : d.val / 2 ^ 120 ≠ 255 := by
      simp only [IpAdmissionView.takes6, unicastSource6, Bool.and_eq_true, bne_iff_ne] at one
      exact one.1.1.2.2
    have direct_ : direct6 h.host _ = true ↔ _ := direct6_iff h.config h.addresses4 h.addresses6 h.groups4 h.groups6 d
    rw [direct6, IpLayerV6.multicast6_natBytes _ (u128_lt _)] at direct_
    rw [at_.host, ← Bool.not_eq_true, ← Bool.not_eq_true (onNet6 _ _), ← not_or]
    have apart := not_congr direct_
    simp [onNet6, onNetwork6, viewIs, hostView] at apart ⊢
    exact apart single
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, held]
  constructor
  · rintro (own | ⟨near, one⟩)
    · exact .inr (.inl own)
    · exact .inr (.inr ⟨_, rfl, .inr ⟨d, rfl, takes.trans one, (off one).mpr near⟩⟩)
  · intro self
    rcases at_.self6 self with own | ⟨clock, when_, one, near⟩
    · exact .inl own
    · obtain rfl : clock = now := UScalar.eq_of_val_eq when_
      have one := takes.symm.trans one
      exact .inr ⟨(off one).mp near, one⟩

/-- **`Host::takes_local_at` says whether an address is the host's own at `now`.** -/
theorem RoutedAt.takes_itself_at (at_ : RoutedAt mem c₀ h s st) (address : fictionet_core.addresses.Address) (now : U64) :
    ∃ answer, Host.takes_local_at mem s.host address now = ok answer ∧
      (answer = true ↔ st.ToSelf c₀ now.val (addrOf address)) := by
  refine ⟨_, at_.inv.reads.takes_local_at_run address now, ?_⟩
  cases address with
  | V4 octets => exact at_.itself4 octets now
  | V6 octets => exact at_.itself6 octets now

/-- `Host::takes_local` asks at the host's own clock. -/
theorem RoutedAt.takes_itself (at_ : RoutedAt mem c₀ h s st) (address : fictionet_core.addresses.Address) :
    ∃ answer, Host.takes_local mem s.host address = ok answer ∧
      (answer = true ↔ st.ToSelf c₀ s.host.now.val (addrOf address)) := at_.takes_itself_at address s.host.now

end IpLayerTop
