import FictionetLayerIp
import CodecMeaning

/-! # `Ip::new`, the one place proofs read it

`new` first checks the settings with `config_valid` and the limits against
the configured MTU with `memory.limits_valid`, and answers `none` when either
refuses. `Ip::build` makes both checks through `new`. It then sizes the arenas from the limits with
`memory.layout` and checks them with `memory.Arenas.fit`. When they are too
small it answers `none`;
otherwise it makes the ICMP ring (`icmp.Icmp.new`), the host (`Host.new`)
and the reassembly table (`reasm.Reassembly.new`) and answers the layer
holding the host and the table.

`ip_new_effect` states a run as `IpNewRun`. It is the only proof that
unfolds `Ip.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

theorem ip_new_eq
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.new mem config limits arenas = (do
      let settings ← config_valid config
      if settings then
        let valid ← memory.limits_valid limits config.mtu
        if valid then
          let need ← memory.layout limits
          let fits ← memory.Arenas.fit mem arenas need
          if fits then
            let owed ← icmp.Icmp.new mem arenas.messages arenas.message_bytes need
            let host ← Host.new mem config arenas.addresses4 arenas.addresses6
              arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6)
            let reasm ← reasm.Reassembly.new mem arenas.reassembly arenas.slots need
            ok (some {
              host := { host with
                path_mtu_entries := need.path_mtu_entries
                address_limits := (need.addresses4, need.addresses6)
                route_limits := (need.routes4, need.routes6) }
              reasm
              deferred_at := core.num.U64.MAX
              retry := none
              failed_v6 := 0#u128 })
          else ok none
        else ok none
      else ok none) := by
  unfold Ip.new
  rfl

/-- Pure branching effect relation of `Ip::new`. -/
inductive IpNewRun
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) → Prop
  /-- A setting is one no host may have. -/
  | badConfig (bad : config_valid config = ok false) :
      IpNewRun mem config limits arenas none
  /-- The limits do not suit the configured MTU. -/
  | invalid (bad : memory.limits_valid limits config.mtu = ok false)
      (settings : config_valid config = ok true) :
      IpNewRun mem config limits arenas none
  /-- The arenas are too small for the layout. -/
  | unfit {layout : memory.Layout}
      (valid : memory.limits_valid limits config.mtu = ok true)
      (layoutCall : memory.layout limits = ok layout)
      (fit : memory.Arenas.fit mem arenas layout = ok false)
      (settings : config_valid config = ok true) :
      IpNewRun mem config limits arenas none
  /-- The arenas fit: the ring, the host and the reassembly table are made. -/
  | created {layout : memory.Layout}
      {owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {hostState : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {reasmState : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      (valid : memory.limits_valid limits config.mtu = ok true)
      (layoutCall : memory.layout limits = ok layout)
      (fit : memory.Arenas.fit mem arenas layout = ok true)
      (icmpNew : icmp.Icmp.new mem arenas.messages arenas.message_bytes layout = ok owed)
      (hostNew : Host.new mem config arenas.addresses4 arenas.addresses6
        arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6) = ok hostState)
      (reasmNew : reasm.Reassembly.new mem arenas.reassembly arenas.slots layout = ok reasmState)
      (hostEq : ip.host = { hostState with
        path_mtu_entries := layout.path_mtu_entries
        address_limits := (layout.addresses4, layout.addresses6)
        route_limits := (layout.routes4, layout.routes6) })
      (reasmEq : ip.reasm = reasmState)
      (deferredEq : ip.deferred_at = core.num.U64.MAX)
      (retryEq : ip.retry = none)
      (failedEq : ip.failed_v6 = 0#u128)
      (settings : config_valid config = ok true) :
      IpNewRun mem config limits arenas (some ip)

theorem ip_new_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))
    (h : Ip.new mem config limits arenas = ok res) :
    IpNewRun mem config limits arenas res := by
  rw [ip_new_eq] at h
  obtain ⟨settings, hsettings, h⟩ := CodecMeaning.bind_eq_ok h
  cases settings with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .badConfig hsettings
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨valid, hvalid, h⟩ := CodecMeaning.bind_eq_ok h
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .invalid hvalid hsettings
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨layout, hlay, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨fit, hfit, h⟩ := CodecMeaning.bind_eq_ok h
  cases fit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .unfit hvalid hlay hfit hsettings
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨owed, howed, h⟩ := CodecMeaning.bind_eq_ok h
    obtain ⟨hostState, hhost, h⟩ := CodecMeaning.bind_eq_ok h
    obtain ⟨reasmState, hreasm, h⟩ := CodecMeaning.bind_eq_ok h
    obtain rfl := Result.ok_injective h
    exact .created hvalid hlay hfit howed hhost hreasm rfl rfl rfl rfl rfl hsettings

theorem ip_new_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))
    (r : IpNewRun mem config limits arenas res) :
    Ip.new mem config limits arenas = ok res := by
  rw [ip_new_eq]
  cases r with
  | badConfig hbad =>
    simp [hbad]
  | invalid hbad hsettings =>
    simp [hbad, hsettings]
  | unfit hvalid hlay hfit hsettings =>
    simp [hsettings, hvalid, hlay, hfit]
  | @created layout owed hostState reasmState ip hvalid hlay hfit howed hhost hreasm hh hr hd hretry hfailed hsettings =>
    simp only [hsettings, hvalid, hlay, hfit, ↓reduceIte, howed, hhost, hreasm, Std.bind_ok,
      ok.injEq, Option.some.injEq]
    cases ip
    dsimp only at hh hr hd hretry hfailed
    subst hh hr hd hretry hfailed
    rfl

/-- Characterization of `Ip::new` in terms of `IpNewRun`. -/
theorem ip_new_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) :
    Ip.new mem config limits arenas = ok res ↔
      IpNewRun mem config limits arenas res :=
  ⟨ip_new_to_run mem config limits arenas res,
   ip_new_of_run mem config limits arenas res⟩

end IpEffect
