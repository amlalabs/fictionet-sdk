import FictionetLayerIp

/-! # `Ip::new`, the one place proofs read it

Effect relation characterizing every branch of `Ip.new`. Calls to
`memory.layout`, `memory.Arenas.fit`, `icmp.Icmp.new`, `Host.new`, and
`reasm.Reassembly.new` appear directly as callee premises without unfolding
them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

/-- Pure branching effect relation of `Ip::new`. -/
inductive IpNewRun
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb) :
    Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb) → Prop
  | unfit {layout : memory.Layout} :
      memory.layout limits = ok layout →
      memory.Arenas.fit mem arenas layout = ok false →
      IpNewRun mem config limits arenas none
  | created {layout : memory.Layout}
      {owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
      {hostState : Host M A4 A6 R4 R6 Sl Re Ms Mb}
      {reasmState : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb}
      {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb} :
      memory.layout limits = ok layout →
      memory.Arenas.fit mem arenas layout = ok true →
      icmp.Icmp.new mem arenas.messages arenas.message_bytes layout = ok owed →
      Host.new mem config arenas.addresses4 arenas.addresses6
        arenas.routes4 arenas.routes6 owed = ok hostState →
      reasm.Reassembly.new mem arenas.reassembly arenas.slots layout = ok reasmState →
      ip.host = hostState →
      ip.reasm = reasmState →
      IpNewRun mem config limits arenas (some ip)

theorem ip_new_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb))
    (h : Ip.new mem config limits arenas = ok res) :
    IpNewRun mem config limits arenas res := by
  unfold Ip.new at h
  obtain ⟨layout, hlay, h⟩ := bind_ok_elim h
  obtain ⟨fit, hfit, h⟩ := bind_ok_elim h
  cases fit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .unfit hlay hfit
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨owed, howed, h⟩ := bind_ok_elim h
    obtain ⟨hostState, hhost, h⟩ := bind_ok_elim h
    obtain ⟨reasmState, hreasm, h⟩ := bind_ok_elim h
    obtain rfl := Result.ok_injective h
    exact .created hlay hfit howed hhost hreasm rfl rfl

theorem ip_new_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb))
    (r : IpNewRun mem config limits arenas res) :
    Ip.new mem config limits arenas = ok res := by
  unfold Ip.new
  cases r with
  | unfit hlay hfit =>
    simp [hlay, hfit]
  | @created layout owed hostState reasmState ip hlay hfit howed hhost hreasm hh hr =>
    simp only [hlay, hfit, ↓reduceIte, howed, hhost, hreasm, Std.bind_ok,
      ok.injEq, Option.some.injEq]
    cases ip
    dsimp only at hh hr
    subst hh hr
    rfl

/-- Characterization of `Ip::new` in terms of `IpNewRun`. -/
theorem ip_new_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb)) :
    Ip.new mem config limits arenas = ok res ↔
      IpNewRun mem config limits arenas res :=
  ⟨ip_new_to_run mem config limits arenas res,
   ip_new_of_run mem config limits arenas res⟩

end IpEffect
