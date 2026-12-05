import DhcpEngine.Lemmas.Server.Lib

/-! # `request::duration`, the one place proofs read it

`duration octets joined`: option 51: the duration of a four-octet value
(`values::be32`, `duration_of`), none otherwise.

Form: branching (three outcomes). `DurationRun` has one constructor per
outcome and `duration_effect` is the iff; `duration_absent`,
`duration_invalid` and `duration_valid` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerReq

/-- A run of `duration`, one constructor per outcome. -/
inductive DurationRun (o : server.request.Octets) (j : Slice U8) : Option Duration → Prop
  /-- The request does not carry option 51. -/
  | absent (missing : o.present = false) : DurationRun o j none
  /-- The option is not four octets. -/
  | invalid (present : o.present = true) (notFour : o.length ≠ 4#usize) : DurationRun o j none
  /-- Four octets: `duration_of` the word `be32` reads at its start. -/
  | valid {w : U32} {d : Duration} (present : o.present = true) (four : o.length = 4#usize)
      (word : values.be32 j o.start = ok w) (dur : duration_of w = ok d) :
      DurationRun o j (some d)

/-- The effect lemma of `request::duration`. -/
theorem duration_effect (o : server.request.Octets) (j : Slice U8) (r : Option Duration) :
    server.request.duration o j = ok r ↔ DurationRun o j r := by
  unfold server.request.duration
  constructor
  · intro h
    cases hp : o.present with
    | false => simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; cases ok_inj h; exact .absent hp
    | true =>
      simp only [hp, ↓reduceIte] at h
      by_cases h4 : o.length = 4#usize
      · simp only [h4, ↓reduceIte] at h
        obtain ⟨w, hw, h⟩ := bind_ok_iff.1 h
        obtain ⟨d, hd, h⟩ := bind_ok_iff.1 h
        cases ok_inj h; exact .valid hp h4 hw hd
      · simp only [h4, ↓reduceIte] at h
        cases ok_inj h; exact .invalid hp h4
  · intro hr
    cases hr with
    | absent hp => simp [hp]
    | invalid hp h4 => simp [hp, h4]
    | valid hp h4 hw hd => simp [hp, h4, hw, hd]

/-- `duration` of an option the request does not carry. -/
theorem duration_absent (o : server.request.Octets) (j : Slice U8) (hp : o.present = false) :
    server.request.duration o j = ok none :=
  (duration_effect o j _).mpr (.absent hp)

/-- `duration` of an option that is not four octets. -/
theorem duration_invalid (o : server.request.Octets) (j : Slice U8) (hp : o.present = true)
    (h4 : o.length ≠ 4#usize) :
    server.request.duration o j = ok none :=
  (duration_effect o j _).mpr (.invalid hp h4)

/-- `duration` of a four-octet option: `duration_of` the word `be32` reads
at its start. -/
theorem duration_valid (o : server.request.Octets) (j : Slice U8) (w : U32) (d : Duration)
    (hp : o.present = true) (h4 : o.length = 4#usize) (hw : values.be32 j o.start = ok w)
    (hd : duration_of w = ok d) :
    server.request.duration o j = ok (some d) :=
  (duration_effect o j _).mpr (.valid hp h4 hw hd)

end DhcpServerReq
