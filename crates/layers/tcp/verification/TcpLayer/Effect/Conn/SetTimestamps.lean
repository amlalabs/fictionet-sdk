module

public import FictionetLayerTcp.Groups.conn_Conn_syn_offer_unsettled
import Library
public import FictionetLayerTcp.Groups.conn_Conn_set_timestamps
import all FictionetLayerTcp.Groups.conn_Conn_set_timestamps

/-! # `Conn::set_timestamps`, the one place proofs read it

Enables or disables offering RFC 7323 Timestamps in the next handshake. An
offer already sent in a SYN and an agreement already made by accepting a SYN
are kept for the current handshake: after this end's SYN has gone, in SYN-
SENT and in the SYN-RECEIVED of a simultaneous open until the crossed
SYN,ACK settles the options, agreement reads the offer that SYN carried (RFC
7323 section 3.2).

`set_timestamps_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.set_timestamps`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_timestamps`. -/
theorem conn.Conn.set_timestamps_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (enabled : Bool) :
  conn.Conn.set_timestamps coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self enabled = (do
  let b ←
    conn.Conn.syn_offer_unsettled coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self
  if b
  then
    let (sto, b1) ←
      match self.incarnation.send_cold.active_ts_offer with
      | conn.SynTimestampOffer.Current =>
        ok (conn.SynTimestampOffer.Current, true)
      | conn.SynTimestampOffer.Off => ok (conn.SynTimestampOffer.Off, false)
      | conn.SynTimestampOffer.On => ok (conn.SynTimestampOffer.On, false)
    if b1
    then
      if self.settings.offer_timestamps
      then
        ok
          {
            self
              with
              incarnation :=
                {
                  self.incarnation
                    with
                    send_cold :=
                      {
                        self.incarnation.send_cold
                          with
                          active_ts_offer := conn.SynTimestampOffer.On
                      }
                },
              settings := { self.settings with offer_timestamps := enabled }
          }
      else
        ok
          {
            self
              with
              incarnation :=
                {
                  self.incarnation
                    with
                    send_cold :=
                      {
                        self.incarnation.send_cold
                          with
                          active_ts_offer := conn.SynTimestampOffer.Off
                      }
                },
              settings := { self.settings with offer_timestamps := enabled }
          }
    else
      ok
        {
          self
            with
            incarnation :=
              {
                self.incarnation
                  with
                  send_cold :=
                    { self.incarnation.send_cold with active_ts_offer := sto }
              },
            settings := { self.settings with offer_timestamps := enabled }
        }
  else
    ok
      {
        self
          with
          settings := { self.settings with offer_timestamps := enabled }
      }) := by
  unfold conn.Conn.set_timestamps; rfl

/-- A live SYN offer is latched once before changing the setting for later SYNs. -/
inductive SetTimestampsRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (enabled : Bool) : conn.Conn B E → Prop
  | settled (offer : conn.Conn.syn_offer_unsettled bR bM eR eM row = ok false) :
      SetTimestampsRun bR bM eR eM row enabled { row with settings.offer_timestamps := enabled }
  | carried (offer : conn.Conn.syn_offer_unsettled bR bM eR eM row = ok true)
      (latched : row.incarnation.send_cold.active_ts_offer ≠ .Current) :
      SetTimestampsRun bR bM eR eM row enabled { row with settings.offer_timestamps := enabled }
  | latched (offer : conn.Conn.syn_offer_unsettled bR bM eR eM row = ok true)
      (pending : row.incarnation.send_cold.active_ts_offer = .Current) :
      SetTimestampsRun bR bM eR eM row enabled
        { row with
          settings.offer_timestamps := enabled
          incarnation.send_cold.active_ts_offer := if row.settings.offer_timestamps then .On else .Off }

theorem conn.Conn.set_timestamps_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (enabled : Bool) (after : conn.Conn B E) :
    conn.Conn.set_timestamps bR bM eR eM row enabled = ok after ↔
      SetTimestampsRun bR bM eR eM row enabled after := by
  rw [conn.Conn.set_timestamps_eq]
  constructor
  · intro run
    obtain ⟨unsettled, offer, result⟩ := Library.bind_ok_inv run
    cases unsettled
    · simp only [Bool.false_eq_true, ↓reduceIte] at result
      obtain rfl := Library.ok_inj result
      exact .settled (offer := offer)
    · cases active : row.incarnation.send_cold.active_ts_offer with
      | Current =>
        cases before : row.settings.offer_timestamps <;>
          simp only [active, before, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at result
        all_goals
          obtain rfl := Library.ok_inj result
          simpa only [before, Bool.false_eq_true, ↓reduceIte] using
            (SetTimestampsRun.latched (enabled := enabled) (offer := offer) (pending := active))
      | Off =>
        simp only [active, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at result
        have same : ({ row with
            incarnation.send_cold.active_ts_offer := .Off
            settings.offer_timestamps := enabled } : conn.Conn B E) =
            { row with settings.offer_timestamps := enabled } := by rw [← active]
        rw [same] at result
        obtain rfl := Library.ok_inj result
        exact .carried (offer := offer) (latched := by simp [active])
      | On =>
        simp only [active, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at result
        have same : ({ row with
            incarnation.send_cold.active_ts_offer := .On
            settings.offer_timestamps := enabled } : conn.Conn B E) =
            { row with settings.offer_timestamps := enabled } := by rw [← active]
        rw [same] at result
        obtain rfl := Library.ok_inj result
        exact .carried (offer := offer) (latched := by simp [active])
  · intro run
    match run with
    | .settled (offer := offer) =>
      simp only [offer, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | .carried (offer := offer) (latched := latched) =>
      cases active : row.incarnation.send_cold.active_ts_offer with
      | Current => exact False.elim (latched active)
      | Off =>
        have same : ({ row with
            incarnation.send_cold.active_ts_offer := .Off
            settings.offer_timestamps := enabled } : conn.Conn B E) =
            { row with settings.offer_timestamps := enabled } := by rw [← active]
        simp only [offer, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same]
      | On =>
        have same : ({ row with
            incarnation.send_cold.active_ts_offer := .On
            settings.offer_timestamps := enabled } : conn.Conn B E) =
            { row with settings.offer_timestamps := enabled } := by rw [← active]
        simp only [offer, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same]
    | .latched (offer := offer) (pending := pending) =>
      cases before : row.settings.offer_timestamps <;>
        simp only [offer, pending, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

end fictionet_layer_tcp

end
