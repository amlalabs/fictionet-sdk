module

public import FictionetLayerTcp.Groups.conn_Conn_set_ecn
import all FictionetLayerTcp.Groups.conn_Conn_set_ecn

/-! # `Conn::set_ecn`, the one place proofs read it

Configures ECN negotiation for future handshakes. A SYN already sent keeps
its original offer (RFC 3168 §6.1.1).

`set_ecn_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.set_ecn`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_ecn`. -/
theorem conn.Conn.set_ecn_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (enabled : Bool) :
  conn.Conn.set_ecn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self enabled = (do
  let e ← if enabled
            then ok conn.Ecn.On
            else ok conn.Ecn.Off
  let (s, b) ←
    match self.incarnation.state with
    | conn.State.Closed => ok (conn.State.Closed, true)
    | conn.State.Listen => ok (conn.State.Listen, true)
    | conn.State.SynSent => ok (conn.State.SynSent, false)
    | conn.State.SynReceived => ok (conn.State.SynReceived, false)
    | conn.State.Established => ok (conn.State.Established, false)
    | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
    | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
    | conn.State.CloseWait => ok (conn.State.CloseWait, false)
    | conn.State.Closing => ok (conn.State.Closing, false)
    | conn.State.LastAck => ok (conn.State.LastAck, false)
    | conn.State.TimeWait => ok (conn.State.TimeWait, false)
  if b
  then
    conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst
      {
        self
          with
          incarnation :=
            {
              self.incarnation
                with
                state := s, ecn := { self.incarnation.ecn with enabled := e }
            },
          settings := { self.settings with offer_ecn := e }
      }
  else
    let b1 ←
      match s with
      | conn.State.Closed => ok false
      | conn.State.Listen => ok false
      | conn.State.SynSent => ok true
      | conn.State.SynReceived => ok false
      | conn.State.Established => ok false
      | conn.State.FinWait1 => ok false
      | conn.State.FinWait2 => ok false
      | conn.State.CloseWait => ok false
      | conn.State.Closing => ok false
      | conn.State.LastAck => ok false
      | conn.State.TimeWait => ok false
    if b1
    then
      if self.incarnation.send.max = self.incarnation.send.iss
      then
        conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst
          {
            self
              with
              incarnation :=
                {
                  self.incarnation
                    with
                    state := s,
                    ecn := { self.incarnation.ecn with enabled := e }
                },
              settings := { self.settings with offer_ecn := e }
          }
      else
        ok
          {
            self
              with
              incarnation := { self.incarnation with state := s },
              settings := { self.settings with offer_ecn := e }
          }
    else
      ok
        {
          self
            with
            incarnation := { self.incarnation with state := s },
            settings := { self.settings with offer_ecn := e }
        }) := by
  unfold conn.Conn.set_ecn; rfl

/-- Before sending a SYN, ECN configuration also changes the current offer. -/
def canUpdateEcnOffer {B E : Type} (row : conn.Conn B E) : Bool :=
  match row.incarnation.state with
  | .Closed | .Listen => true
  | .SynSent => decide (row.incarnation.send.max = row.incarnation.send.iss)
  | _ => false

def ecnOffer {B E : Type} (row : conn.Conn B E) (enabled : Bool) : conn.Conn B E :=
  { row with settings.offer_ecn := if enabled then .On else .Off }

def ecnOfferNow {B E : Type} (row : conn.Conn B E) (enabled : Bool) : conn.Conn B E :=
  { ecnOffer row enabled with incarnation.ecn.enabled := if enabled then .On else .Off }

inductive SetEcnRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (enabled : Bool) : conn.Conn B E → Prop
  | current {after : conn.Conn B E}
      (canUpdate : canUpdateEcnOffer row = true)
      (refresh : conn.Conn.refresh_cold_mask bR bM eR eM (ecnOfferNow row enabled) = ok after) :
      SetEcnRun bR bM eR eM row enabled after
  | future (cannotUpdate : canUpdateEcnOffer row = false) :
      SetEcnRun bR bM eR eM row enabled (ecnOffer row enabled)

private theorem set_ecn_offer_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (enabled : Bool) :
    conn.Conn.set_ecn bR bM eR eM row enabled =
      if canUpdateEcnOffer row then
        conn.Conn.refresh_cold_mask bR bM eR eM (ecnOfferNow row enabled)
      else ok (ecnOffer row enabled) := by
  rw [conn.Conn.set_ecn_eq]
  cases state : row.incarnation.state <;> cases enabled <;>
    simp [state, canUpdateEcnOffer, ecnOffer, ecnOfferNow, bind_ok, uncurry_apply_pair]
  all_goals rw [← state]

theorem conn.Conn.set_ecn_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (enabled : Bool) (after : conn.Conn B E) :
    conn.Conn.set_ecn bR bM eR eM row enabled = ok after ↔
      SetEcnRun bR bM eR eM row enabled after := by
  rw [set_ecn_offer_eq]
  constructor
  · intro run
    cases update : canUpdateEcnOffer row
    · simp only [update, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at run
      subst after
      exact .future (cannotUpdate := update)
    · simp only [update, ↓reduceIte] at run
      exact .current (canUpdate := update) (refresh := run)
  · intro run
    match run with
    | .current (canUpdate := canUpdate) (refresh := refresh) =>
      simpa only [canUpdate, ↓reduceIte] using refresh
    | .future (cannotUpdate := cannotUpdate) =>
      simp only [cannotUpdate, Bool.false_eq_true, ↓reduceIte]

end fictionet_layer_tcp

end
