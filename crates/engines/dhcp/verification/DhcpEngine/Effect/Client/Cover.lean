import FictionetEngineDhcp.Groups.cover
import DhcpEngine.Effect.Result

/-! # `cover`, the one place proofs read it

Form: Run + iff (`CoverRun`, `cover_effect`).

`cover` adds `code` to the covered codes (`Codes.add`) when the index holds
it (`dhcp.Index.has`), it is not the vendor option 43 or the client has a
vendor class, and the message carries it as a valid configuration
parameter (`parameter_in`). `cover_effect` states a run as `CoverRun`. It
is the only proof that unfolds `cover`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (asRef : core.convert.AsRef B (Slice U8))

/-- A run of `cover`: one constructor per outcome. -/
inductive CoverRun (covered : Codes) (idx : dhcp.Index) (sc : Slice U8) (m : Received B)
    (vendor : Bool) (code : U8) : Codes × Slice U8 → Prop
  | skipped {b : Bool} (has : dhcp.Index.has idx code = ok b)
      (skip : ¬ (b && ((code != 43#u8) || vendor)) = true) :
      CoverRun covered idx sc m vendor code (covered, sc)
  | invalid {b : Bool} {sc₁ : Slice U8} (has : dhcp.Index.has idx code = ok b)
      (take : (b && ((code != 43#u8) || vendor)) = true)
      (param : parameter_in asRef idx sc m code = ok (false, sc₁)) :
      CoverRun covered idx sc m vendor code (covered, sc₁)
  | added {b : Bool} {sc₁ : Slice U8} {covered₁ : Codes} (has : dhcp.Index.has idx code = ok b)
      (take : (b && ((code != 43#u8) || vendor)) = true)
      (param : parameter_in asRef idx sc m code = ok (true, sc₁))
      (add : Codes.add covered code = ok covered₁) :
      CoverRun covered idx sc m vendor code (covered₁, sc₁)

/-- The effect lemma of `cover`. -/
theorem cover_effect (covered : Codes) (idx : dhcp.Index) (sc : Slice U8) (m : Received B)
    (vendor : Bool) (code : U8) (r : Codes × Slice U8) :
    cover asRef covered idx sc m vendor code = ok r ↔
      CoverRun asRef covered idx sc m vendor code r := by
  unfold cover
  constructor
  · intro h
    obtain ⟨b, hh, h⟩ := bind_eq_ok.mp h
    by_cases ht : (b && ((code != 43#u8) || vendor)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)] at h
      obtain ⟨⟨b1, sc₁⟩, hp, h⟩ := bind_eq_ok.mp h
      cases b1 with
      | false => rw [← ok_inj h]; exact .invalid hh ht hp
      | true =>
        obtain ⟨covered₁, ha, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .added hh ht hp ha
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)] at h
      rw [← ok_inj h]
      exact .skipped hh ht
  · intro run
    cases run with
    | skipped hh ht =>
      refine bind_eq_ok.mpr ⟨_, hh, ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
    | invalid hh ht hp =>
      refine bind_eq_ok.mpr ⟨_, hh, ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      exact bind_eq_ok.mpr ⟨_, hp, rfl⟩
    | added hh ht hp ha =>
      refine bind_eq_ok.mpr ⟨_, hh, ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      exact bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, ha, rfl⟩⟩

end DhcpEffect
