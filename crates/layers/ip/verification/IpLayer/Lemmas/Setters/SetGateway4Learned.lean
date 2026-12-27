import FictionetLayerIp.Groups.Ip_set_gateway4
import Library

/-! # What `Ip.set_gateway4` runs, read off its steps

`Ip::set_gateway4` takes the host's own Redirect out (`Host.take_redirect4`), writes the new
IPv4 default gateway and forgets the last IPv4 route looked up, puts back the Redirect handed
in, or with none the one it took (`Host.keep_redirect4`), and rechecks the owed IPv4 messages
(`Host.revalidate_owed`). `set_gateway4_learned` reads the call with a Redirect handed in,
`set_gateway4_own` with none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip.set_gateway4` with a Redirect `r` handed in: the host's own one is taken out and
dropped, and `r` is put back if it still stands under the new gateway. -/
theorem set_gateway4_learned (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (g : U32) (r : Redirect4) :
    Ip.set_gateway4 mem ip now g (some r) = ok out ↔
      ∃ own h kept,
        Host.take_redirect4 mem ip.host now = ok (own, h) ∧
        Host.keep_redirect4 mem
          { h with
              config := { h.config with gateway4 := g }
              last4 := (0#u32, none)
              last4_until := core.num.U64.MAX } now (some r) = ok kept ∧
        Host.revalidate_owed mem kept now .V4 = ok out.host ∧
        out = { ip with host := out.host } := by
  unfold Ip.set_gateway4
  constructor
  · intro run
    obtain ⟨⟨own, h⟩, taken, run⟩ := Library.bind_ok_inv run
    obtain ⟨learned, chosen, run⟩ := Library.bind_ok_inv run
    obtain ⟨kept, keeps, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, checked, shape⟩ := Library.bind_ok_inv run
    have pick : learned = some r := (Library.ok_inj chosen).symm
    subst pick
    refine ⟨own, h, kept, taken, keeps, ?_, ?_⟩
    · rw [← Library.ok_inj shape]; exact checked
    · rw [← Library.ok_inj shape]
  · rintro ⟨own, h, kept, taken, keeps, checked, shape⟩
    refine Library.bind_eq_ok.mpr ⟨(own, h), taken, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨some r, rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨kept, keeps, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨out.host, checked, ?_⟩
    conv_rhs => rw [shape]

/-- `Ip.set_gateway4` with no Redirect handed in: the host's own one is taken out and put back
if it still stands under the new gateway. -/
theorem set_gateway4_own (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (g : U32) :
    Ip.set_gateway4 mem ip now g none = ok out ↔
      ∃ own h kept,
        Host.take_redirect4 mem ip.host now = ok (own, h) ∧
        Host.keep_redirect4 mem
          { h with
              config := { h.config with gateway4 := g }
              last4 := (0#u32, none)
              last4_until := core.num.U64.MAX } now own = ok kept ∧
        Host.revalidate_owed mem kept now .V4 = ok out.host ∧
        out = { ip with host := out.host } := by
  unfold Ip.set_gateway4
  constructor
  · intro run
    obtain ⟨⟨own, h⟩, taken, run⟩ := Library.bind_ok_inv run
    obtain ⟨learned, chosen, run⟩ := Library.bind_ok_inv run
    obtain ⟨kept, keeps, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, checked, shape⟩ := Library.bind_ok_inv run
    have pick : own = learned := Library.ok_inj chosen
    subst pick
    refine ⟨own, h, kept, taken, keeps, ?_, ?_⟩
    · rw [← Library.ok_inj shape]; exact checked
    · rw [← Library.ok_inj shape]
  · rintro ⟨own, h, kept, taken, keeps, checked, shape⟩
    refine Library.bind_eq_ok.mpr ⟨(own, h), taken, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨own, rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨kept, keeps, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨out.host, checked, ?_⟩
    conv_rhs => rw [shape]

end IpLayerSetters
