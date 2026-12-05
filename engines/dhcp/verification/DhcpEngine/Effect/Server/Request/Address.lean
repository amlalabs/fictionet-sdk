import DhcpEngine.Lemmas.Server.Lib

/-! # `request::address`, the one place proofs read it

`address octets joined`: an address option: absent, a valid address when it
is four octets (`values::be32`), invalid otherwise.

Form: branching (three outcomes). `AddressRun` has one constructor per
outcome and `address_effect` is the iff; `address_absent`,
`address_invalid` and `address_valid` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerReq

/-- A run of `address`, one constructor per outcome. -/
inductive AddressRun (o : server.request.Octets) (j : Slice U8) : server.request.Address → Prop
  /-- The request does not carry the option. -/
  | absent (missing : o.present = false) : AddressRun o j .Absent
  /-- The option is not four octets. -/
  | invalid (present : o.present = true) (notFour : o.length ≠ 4#usize) :
      AddressRun o j .Invalid
  /-- Four octets: the word `be32` reads at its start. -/
  | valid {w : U32} (present : o.present = true) (four : o.length = 4#usize)
      (word : values.be32 j o.start = ok w) : AddressRun o j (.Valid w)

/-- The effect lemma of `request::address`. -/
theorem address_effect (o : server.request.Octets) (j : Slice U8) (a : server.request.Address) :
    server.request.address o j = ok a ↔ AddressRun o j a := by
  unfold server.request.address
  constructor
  · intro h
    cases hp : o.present with
    | false => simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; cases ok_inj h; exact .absent hp
    | true =>
      simp only [hp, ↓reduceIte] at h
      by_cases h4 : o.length = 4#usize
      · simp only [h4, ↓reduceIte] at h
        obtain ⟨w, hw, h⟩ := bind_ok_iff.1 h
        cases ok_inj h; exact .valid hp h4 hw
      · simp only [h4, ↓reduceIte] at h
        cases ok_inj h; exact .invalid hp h4
  · intro hr
    cases hr with
    | absent hp => simp [hp]
    | invalid hp h4 => simp [hp, h4]
    | valid hp h4 hw => simp [hp, h4, hw]

/-- `address` of an option the request does not carry. -/
theorem address_absent (o : server.request.Octets) (j : Slice U8) (hp : o.present = false) :
    server.request.address o j = ok .Absent :=
  (address_effect o j _).mpr (.absent hp)

/-- `address` of an option that is not four octets. -/
theorem address_invalid (o : server.request.Octets) (j : Slice U8) (hp : o.present = true)
    (h4 : o.length ≠ 4#usize) :
    server.request.address o j = ok .Invalid :=
  (address_effect o j _).mpr (.invalid hp h4)

/-- `address` of a four-octet option: the word `be32` reads at its start. -/
theorem address_valid (o : server.request.Octets) (j : Slice U8) (w : U32)
    (hp : o.present = true) (h4 : o.length = 4#usize) (hw : values.be32 j o.start = ok w) :
    server.request.address o j = ok (.Valid w) :=
  (address_effect o j _).mpr (.valid hp h4 hw)

end DhcpServerReq
