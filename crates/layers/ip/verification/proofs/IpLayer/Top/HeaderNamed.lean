import IpLayer.Top.SourceHeld

/-! # A send that gets a header names its source, unless it is an initializing host's -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

private theorem route6_named {d : Std.Array U8 16#usize} {answer} (aim : rq.destination = .V6 d) (plain : rq.initializing = false)
    (route : Host.route6_for mem host rq (core.num.U128.from_be_bytes d) = ok answer) (taken : answer ≠ .Err (.Never .Arguments)) :
    ∃ s, rq.source = .V6 s ∧ core.num.U128.from_be_bytes s ≠ 0#u128 := by
  cases (route6_for_effect mem _ _ _ _).mp route with
  | v4Source | extension | badDestination | badSource => exact (taken rfl).elim
  | checked source _ _ _ _ _ _ pick =>
    cases pick with
    | unspecified _ asked => cases plain.symm.trans (initializing_of_asked6 aim asked)
    | unspecifiedRefused => exact (taken rfl).elim
    | cached named | lookup named => exact ⟨_, source, named⟩

/-- Its source is specified, and of the family of its destination. -/
theorem header_now_named {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (plain : rq.initializing = false) (run : Host.header_for mem host rq = ok (.Now head)) :
    match rq.destination with
    | .V4 _ => ∃ s, rq.source = .V4 s ∧ core.num.U32.from_be_bytes s ≠ 0#u32
    | .V6 _ => ∃ s, rq.source = .V6 s ∧ core.num.U128.from_be_bytes s ≠ 0#u128 := by
  have top_zero {s : U32} {top : U32} (shift : s >>> 24#i32 = ok top) (named : top ≠ 0#u32) : s ≠ 0#u32 := by
    rintro rfl
    exact named (Library.ok_inj (shift.symm.trans rfl))
  cases (header_for_effect mem _ _ _).mp run with
  | unspecified _ _ _ _ _ asked =>
    rw [initialization4_eq] at asked
    have yes := Library.ok_inj asked
    simp only [initializing4, Bool.and_eq_true] at yes
    cases plain.symm.trans yes.1.1.1
  | held aim source _ top named | anyIp aim source _ top named => rw [aim]; exact ⟨_, source, top_zero top named⟩
  | v6 aim hop =>
    rw [aim]
    cases (hop6_for_effect mem _ _ _ _).mp hop with
    | noHop route | fits route => exact route6_named aim plain route nofun
  | v6Refused aim hop =>
    rw [aim]
    cases (hop6_for_effect mem _ _ _ _).mp hop with
    | refused route => exact route6_named aim plain route nofun

#print axioms header_now_named

end IpLayerTop
