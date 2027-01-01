import FictionetLayerIp.Groups.Host_wrap
import IpLayer.Top.WrittenHeader
import Library

/-! # `Host::wrap` writes the plain header, and then takes the options in -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}

/-- `Host::wrap` writes the plain header and then takes the options in. -/
theorem host_wrap_eq : Host.wrap mem host now send out = (do
    let (after, plain) ← Host.wrap_bare mem host now send out
    let out' ← withOptions send.options plain after.now
    ok (after, out')) := by
  have none_ : (UScalar.cast .Usize send.options.len != 0#usize) = true ↔ send.options.len ≠ 0#u8 := by
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv]; scalar_tac
  simp only [Host.wrap, Host.wrap_and_take_in, fictionet_interface_datagrams.Leading.octets, bind_ok, none_, ne_eq, ite_not,
    withOptions]
  split <;> simp [*]
  exact (Std.bind_pure _).symm

theorem host_wrap_effect : Host.wrap mem host now send out = ok (after, out') ↔
    ∃ plain, Host.wrap_bare mem host now send out = ok (after, plain) ∧
      withOptions send.options plain after.now = ok out' := by
  rw [host_wrap_eq]
  constructor
  · intro run
    obtain ⟨_, wrote, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, took, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨_, wrote, took⟩
  · rintro ⟨_, wrote, took⟩
    simp only [wrote, took, bind_ok, uncurry_apply_pair]

/-- A datagram without options has the plain header. -/
theorem host_wrap_bare (bare : send.options.len = 0#u8) :
    Host.wrap mem host now send out = ok (after, out') ↔ Host.wrap_bare mem host now send out = ok (after, out') := by
  simp [host_wrap_effect, withOptions, bare]

end IpEffect
