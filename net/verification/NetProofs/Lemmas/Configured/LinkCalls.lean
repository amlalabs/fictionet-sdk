import LinkLayer.Top.Driven
import LinkLayer.Step.Driven.Calls

/-! # The calls `configure` makes on the link, kept by a relation that meets the spec

`Held R s`: the link `s` is related by `R` to some log and to what crossed,
and what crossed is API calls from above and what went up (`CallsOnly`).
A relation that meets the link's RFC spec (`Meets`) keeps it through every
call `Stack::configure` makes on the link: `address4`, `request` at the
link's own clock, and `pull`. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetConfigured

/-- `R` meets the link's RFC spec (`rfc/link`), for some reading of it. -/
def Meets (R : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → LinkDriven.Crossed → Prop) :
    Prop :=
  ∃ (B U W D : Type) (r : Machines.Rfc _root_.Link.Calls.Ev B U W D),
    ∃ rd bound back backUp sized sizedDown,
    Machines.Calls.MeetsRfc LinkLayerState.linkTakes LinkLayerState.linkApi r rd bound back backUp R
      sized sizedDown

/-- `s` is related by `R`, and only API calls and what went up crossed. -/
def Held (R : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → LinkDriven.Crossed → Prop)
    (s : LinkLayerState.ArrayLink) : Prop :=
  ∃ l h, R s l h ∧ LinkDriven.CallsOnly h

variable {R : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → LinkDriven.Crossed → Prop}

theorem callsOnly_append {h t : LinkDriven.Crossed} (calls : LinkDriven.CallsOnly h)
    (more : LinkDriven.CallsOnly t) : LinkDriven.CallsOnly (h ++ t) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact calls x hx
  · exact more x hx

theorem callsOnly_call (q : fictionet_interface_packets.LinkCall)
    (a : fictionet_interface_packets.LinkAnswer) :
    LinkDriven.CallsOnly [.above (.call q), .up (.answer a)] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem callsOnly_pulled
    (p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))) :
    LinkDriven.CallsOnly (Machines.Calls.pulled p : LinkDriven.Crossed) := by
  intro x hx
  cases p with
  | Up a =>
    simp only [Machines.Calls.pulled, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact Or.inr ⟨_, hx⟩
  | Taken => simp [Machines.Calls.pulled] at hx
  | Nothing => simp [Machines.Calls.pulled] at hx

theorem still_now (s : LinkLayerState.ArrayLink) : (Machines.callNow s.now).val ≤ s.now.val := by
  rw [Machines.callNow_val]
  exact Nat.min_le_left _ _

/-- `address4` keeps `Held`. -/
theorem held_address4 (meets : Meets R) {s s' : LinkLayerState.ArrayLink}
    {rq : fictionet_interface_packets.Address4Request} (held : Held R s)
    (run : fictionet_layer_link.Link.address4 LinkLayerState.Mem s rq = ok s') : Held R s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, m⟩ := meets
  obtain ⟨_, _, rel, calls⟩ := held
  obtain ⟨_, rel', -, -⟩ := LinkDriven.address4_keeps m rel s.now (still_now s) rq run
  exact ⟨_, _, rel', callsOnly_append calls (callsOnly_call _ _)⟩

/-- `request` at the link's own clock keeps `Held`. -/
theorem held_request (meets : Meets R) {s s' : LinkLayerState.ArrayLink}
    {rq : fictionet_interface_packets.AddressRequest} (held : Held R s)
    (run : fictionet_layer_link.discovery.Link.request LinkLayerState.Mem s s.now rq = ok s') :
    Held R s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, m⟩ := meets
  obtain ⟨_, _, rel, calls⟩ := held
  obtain ⟨_, rel', -, -⟩ := LinkDriven.request_keeps m rel s.now (still_now s) rq run
  exact ⟨_, _, rel', callsOnly_append calls (callsOnly_call _ _)⟩

/-- `pull` keeps `Held`. -/
theorem held_pull (meets : Meets R) {s s' : LinkLayerState.ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))} (held : Held R s)
    (run : LinkLayerState.linkTakes.pull s now = ok (p, s')) : Held R s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, m⟩ := meets
  obtain ⟨_, _, rel, calls⟩ := held
  obtain ⟨_, _, _, pulled, rel', -⟩ := m.pull now rel
  rw [run] at pulled
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj pulled)
  exact ⟨_, _, rel', callsOnly_append calls (callsOnly_pulled _)⟩

end NetConfigured
