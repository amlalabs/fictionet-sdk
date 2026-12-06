import FictionetLayerIp
import CodecMeaning

/-! # `Ip::new`, the one place proofs read it

`new` sizes the arenas from the limits with `memory.layout` and checks them
with `memory.Arenas.fit`. When they are too small it answers `none`;
otherwise it makes the ICMP ring (`icmp.Icmp.new`), the host (`Host.new`)
and the reassembly table (`reasm.Reassembly.new`) and answers the layer
holding the host and the table.

`ip_new_effect` states a run as `IpNewRun`. It is the only proof that
unfolds `Ip.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Pure branching effect relation of `Ip::new`. -/
inductive IpNewRun
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb) :
    Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb) → Prop
  /-- The arenas are too small for the layout. -/
  | unfit {layout : memory.Layout}
      (layoutCall : memory.layout limits = ok layout)
      (fit : memory.Arenas.fit mem arenas layout = ok false) :
      IpNewRun mem config limits arenas none
  /-- The arenas fit: the ring, the host and the reassembly table are made. -/
  | created {layout : memory.Layout}
      {owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
      {hostState : Host M A4 A6 R4 R6 Sl Re Ms Mb}
      {reasmState : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb}
      {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
      (layoutCall : memory.layout limits = ok layout)
      (fit : memory.Arenas.fit mem arenas layout = ok true)
      (icmpNew : icmp.Icmp.new mem arenas.messages arenas.message_bytes layout = ok owed)
      (hostNew : Host.new mem config arenas.addresses4 arenas.addresses6
        arenas.routes4 arenas.routes6 owed = ok hostState)
      (reasmNew : reasm.Reassembly.new mem arenas.reassembly arenas.slots layout = ok reasmState)
      (hostEq : ip.host = hostState)
      (reasmEq : ip.reasm = reasmState) :
      IpNewRun mem config limits arenas (some ip)

theorem ip_new_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb))
    (h : Ip.new mem config limits arenas = ok res) :
    IpNewRun mem config limits arenas res := by
  unfold Ip.new at h
  obtain ⟨layout, hlay, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨fit, hfit, h⟩ := CodecMeaning.bind_eq_ok h
  cases fit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .unfit hlay hfit
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨owed, howed, h⟩ := CodecMeaning.bind_eq_ok h
    obtain ⟨hostState, hhost, h⟩ := CodecMeaning.bind_eq_ok h
    obtain ⟨reasmState, hreasm, h⟩ := CodecMeaning.bind_eq_ok h
    obtain rfl := Result.ok_injective h
    exact .created hlay hfit howed hhost hreasm rfl rfl

theorem ip_new_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb)) :
    Ip.new mem config limits arenas = ok res ↔
      IpNewRun mem config limits arenas res :=
  ⟨ip_new_to_run mem config limits arenas res,
   ip_new_of_run mem config limits arenas res⟩

end IpEffect
