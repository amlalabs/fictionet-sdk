module

public import FictionetLayerTcp.Groups.conn_Conn_set_hop_limit
import Library
import all FictionetLayerTcp.Groups.conn_Conn_set_hop_limit

/-! # `Conn::set_hop_limit`, the one place proofs read it

Sets the per-connection IP TTL / Hop Limit (RFC 9293 section 3.9.2,
MUST-49); ignores zero (RFC 1122 section 3.2.1.7).

`set_hop_limit_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.set_hop_limit`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_hop_limit`. -/
theorem conn.Conn.set_hop_limit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (hop_limit : Option Std.U8) :
  conn.Conn.set_hop_limit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self hop_limit = (do
  match hop_limit with
  | none =>
    let self1 ←
      conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst
        { self with settings := { self.settings with hop_limit := none } }
    ok (true, self1)
  | some v =>
    if v = 0#u8
    then ok (false, self)
    else
      let self1 ←
        conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst
          { self with settings := { self.settings with hop_limit } }
      ok (true, self1)) := by
  unfold conn.Conn.set_hop_limit; rfl

/-- Zero is refused. Every accepted value is written before refreshing the
row's cold mask. -/
inductive SetHopLimitRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : Option U8 → Bool → conn.Conn B E → Prop
  | zero : SetHopLimitRun bR bM eR eM row (some 0#u8) false row
  | accepted {limit : Option U8} {after : conn.Conn B E}
      (validLimit : limit ≠ some 0#u8)
      (refresh : conn.Conn.refresh_cold_mask bR bM eR eM
        { row with settings.hop_limit := limit } = ok after) :
      SetHopLimitRun bR bM eR eM row limit true after

theorem conn.Conn.set_hop_limit_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (limit : Option U8) (accepted : Bool) (after : conn.Conn B E) :
    conn.Conn.set_hop_limit bR bM eR eM row limit = ok (accepted, after) ↔
      SetHopLimitRun bR bM eR eM row limit accepted after := by
  rw [conn.Conn.set_hop_limit_eq]
  constructor
  · intro run
    cases limit with
    | none =>
      obtain ⟨_, refresh, result⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
      exact .accepted (validLimit := fun impossible => nomatch impossible) (refresh := refresh)
    | some value =>
      by_cases zero : value = 0#u8
      · subst value
        simp only [↓reduceIte] at run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact .zero
      · simp only [zero, ↓reduceIte] at run
        obtain ⟨_, refresh, result⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
        exact .accepted (validLimit := fun same => zero (Option.some.inj same)) (refresh := refresh)
  · intro run
    match run with
    | .zero => rfl
    | .accepted (validLimit := validLimit) (refresh := refresh) =>
      cases limit with
      | none => simp only [refresh, bind_ok]
      | some value =>
        have nonzero : value ≠ 0#u8 := fun zero => validLimit (congrArg some zero)
        simp only [nonzero, ↓reduceIte, refresh, bind_ok]

end fictionet_layer_tcp

end
