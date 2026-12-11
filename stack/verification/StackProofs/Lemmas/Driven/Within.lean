import StackProofs.Top.Driven.Rel

/-! # The driven relation within a call: `Grown`

A fused call of the stack calls the link, IP and the two transports one
after another, each at the stack's time `T` (`last_now`). Between those
layer calls the stack is not yet related by `Rel` (the stack's own facts,
`Own`, are put right at the end of the call: the link deadline is synced
last). `Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g T link ip tcp udp H` is what
holds in between: each layer related by its own relation to a log grown from
its part of `g` by events stamped at the clock it reads at `T` (`Stamped`),
the four joined (`Joins`).

* `Grown.start`: a related state is grown, with nothing added.
* `Grown.finish`: a grown state whose own facts hold is within the stack's
  call at `T` (`StackWithin` of `Rel`).
* `Grown.link`, `Grown.ip`, `Grown.tcp`, `Grown.udp`: one layer's log grows by
  events at the clock it reads at `T`, the joins given anew.

Shared by the step files of `Step/Driven/` (D-S1 to D-S5). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₁ E₂ E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
  {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}

/-- What crossed the two transports' sides taken together. -/
abbrev PairLog (Q₃ X₃ Q₄ X₄ : Type) :=
  PairEv IpUp IpReq Unreachable TcpUp UdpUp fictionet_core.layer.NoUnit fictionet_core.layer.NoUnit
    fictionet_interface_streams.tcp.TcpError fictionet_interface_datagrams_with_ports.RecvError Q₃ Q₄
    X₃ X₄ Refusal

/-- The driven stack's joins: TCP first, UDP second, by protocol number. -/
abbrev DJoins {Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type} (h₁ : List (LinkEv Q₁ A₁)) (h₂ : List (IpEv Q₂ A₂))
    (hp : List (PairLog Q₃ X₃ Q₄ X₄)) (h₃ : List (TcpEv Q₃ X₃)) (h₄ : List (UdpEv Q₄ X₄))
    (H : List (DrivenEv Q₃ X₃ Q₄ X₄)) : Prop :=
  Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H

/-- **Within a call.** The link `link`, IP `ip` and the hosts `tcp`, `udp`
each related by its relation to a log grown from its part of `g` by events
stamped at the clock it reads at `T`, the four joined, `H` what crossed the
stack's outer sides. -/
def Grown (r₁ : Rfc E₁ B₁ U₁ W₁ D₁) (r₂ : Rfc E₂ B₂ U₂ W₂ D₂) (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop)
    (Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop)
    (g : List (Part E₁ E₂ E₃ E₄)) (T : U64) (link : LinkState) (ip : (IpState R MB))
    (tcp : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (udp : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (H : List (DrivenEv Q₃ X₃ Q₄ X₄)) : Prop :=
  ∃ l₁ l₂ l₃ l₄ h₁ h₂ hp h₃ h₄,
    Rel₁ link l₁ h₁ ∧ Rel₂ ip l₂ h₂ ∧ Rel₃ tcp l₃ h₃ ∧ Rel₄ udp l₄ h₄ ∧
    Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H ∧
    Stamped r₁ (bottoms g) T l₁ ∧ Stamped r₂ (middles g) T l₂ ∧ Stamped r₃ (firsts g) T l₃ ∧
    Stamped r₄ (seconds g) T l₄

section
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- A related state is grown, with nothing added; its own facts hold. -/
theorem Grown.start {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (T : U64) (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) :
    Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g T s.stack.link s.stack.ip s.up.tcp s.up.udp H ∧ Own s := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, o⟩ := hr
  exact ⟨⟨_, _, _, _, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, Stamped.refl _ _, Stamped.refl _ _,
    Stamped.refl _ _, Stamped.refl _ _⟩, o⟩

/-- **The end of a call.** A grown state whose own facts hold is within the
stack's calls at `T`. -/
theorem Grown.finish {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {T : U64} {H : List (DrivenEv Q₃ X₃ Q₄ X₄)}
    (hg : Grown r₁ r₂ r₃ r₄ Rel₁ Rel₂ Rel₃ Rel₄ g T s.stack.link s.stack.ip s.up.tcp s.up.udp H)
    (o : Own s) : StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g T s H := by
  obtain ⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩ := hg
  obtain ⟨es₁, rfl, -⟩ := id t₁
  obtain ⟨es₂, rfl, -⟩ := id t₂
  obtain ⟨es₃, rfl, -⟩ := id t₃
  obtain ⟨es₄, rfl, -⟩ := id t₄
  refine ⟨g ++ gather es₁ es₂ es₃ es₄, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h₁, h₂, hp, h₃, h₄, ?_, ?_, ?_, ?_, j, o⟩ <;> simpa
  · simpa using t₁
  · simpa using t₂
  · simpa using t₃
  · simpa using t₄

/-- A `do` block that returns: its first call returned. -/
theorem bind_ok_inv {α β : Type} {m : Result α} {k : α → Result β} {r : β}
    (h : Std.bind m k = ok r) : ∃ a, m = ok a ∧ k a = ok r := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k' => simp at h
  | div => simp at h

/-- A layer's log grows by events at the clock it reads at `T`. -/
theorem stamped_grow {E B U W D : Type} {r : Rfc E B U W D} {g l es : List E} {T : U64}
    (hl : Stamped r g T l) (at' : r.At (r.clock l T) es)
    (on : OnTime r l es (r.clock l T) (r.clock l T)) : Stamped r g T (l ++ es) :=
  Stamped.grow hl at' on

/-- Two growths in a row (a call, then the refusal it answers). -/
theorem stamped_grow₂ {E B U W D : Type} {r : Rfc E B U W D} {g l es es' : List E} {T : U64}
    (hl : Stamped r g T l) (at' : r.At (r.clock l T) es)
    (on : OnTime r l es (r.clock l T) (r.clock l T))
    (at'' : r.At (r.clock (l ++ es) T) es')
    (on' : OnTime r (l ++ es) es' (r.clock (l ++ es) T) (r.clock (l ++ es) T)) :
    Stamped r g T (l ++ es ++ es') :=
  Stamped.grow (Stamped.grow hl at' on) at'' on'

end

end StackDriven
