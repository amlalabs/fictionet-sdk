import FictionetLayerTcp.Groups.arrive_Conn_echoes_unsent
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Conn.TxTsval
import Library

/-! # `Conn::echoes_unsent`, the one place proofs read it

`arrive.Conn.echoes_unsent self stamps` checks whether, in `SYN-SENT` with
Timestamps offered, `stamps` carries a nonzero `TSecr` outside the 32-bit
`TSval` window `[first, now]` sent since the first SYN (`retrans.una_since`).

`echoes_unsent_eq` reduces every call to the pure predicate `echoesUnsent`.
This is the only file that unfolds `arrive.Conn.echoes_unsent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpLayerUser TcpLayerTopCloseSpec

set_option autoImplicit false

namespace TcpEffect

/-- Pure reading of `arrive.Conn.echoes_unsent` at arrival time `now`: true when
the SYN offered Timestamps, `stamps` carries a nonzero `echo`, and `echo - first`
exceeds the 32-bit elapsed time `now - una_since` since the first SYN's `TSval`
`first = una_since + ts_offset`. -/
def echoesUnsentAt {B E : Type} (self : conn.Conn B E) (now : Nat)
    (stamps : Option (U32 × U32)) : Bool :=
  if connSynTimestampOffer self then
    match stamps with
    | none => false
    | some (_, echo) =>
      if echo = 0#u32 then false
      else
        let first := UInt32.ofNat self.incarnation.retrans.una_since.val +
          UInt32.ofNat self.incarnation.send_cold.ts_offset.val
        decide (UInt32.ofNat now - UInt32.ofNat self.incarnation.retrans.una_since.val <
          UInt32.ofNat echo.val - first)
  else false

/-- Pure reading of `arrive.Conn.echoes_unsent` at the row's current clock `self.now`. -/
def echoesUnsent {B E : Type} (self : conn.Conn B E) (stamps : Option (U32 × U32)) : Bool :=
  echoesUnsentAt self self.now.val stamps

private theorem wrapping_sub_to_uint32 (a b : U32) :
    UInt32.ofNat (core.num.U32.wrapping_sub a b).val =
      UInt32.ofNat a.val - UInt32.ofNat b.val := by
  have ha : a.val < 2 ^ 32 := a.hBounds
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hws : (core.num.U32.wrapping_sub a b).val = (a.val + 4294967296 - b.val) % 4294967296 := by
    rw [core.num.U32.wrapping_sub_val_eq]
    have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
    rw [h32]
    omega
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub, hws]
  simp only [UInt32.toNat_ofNat']
  omega

private theorem uint32_add_sub_cancel (a b c : UInt32) : (a + c) - (b + c) = a - b := by
  calc
    (a + c) - (b + c) = ((a - b) + b + c) - (b + c) := by rw [UInt32.sub_add_cancel]
    _ = a - b := by rw [UInt32.add_assoc, UInt32.add_sub_cancel]

/-- `arrive.Conn.echoes_unsent` always succeeds with `echoesUnsent self stamps`. -/
theorem echoes_unsent_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (stamps : Option (U32 × U32)) :
    arrive.Conn.echoes_unsent iR iM eR eM self stamps = ok (echoesUnsent self stamps) := by
  unfold arrive.Conn.echoes_unsent echoesUnsent echoesUnsentAt
  rw [syn_timestamp_offer_readback, bind_ok]
  cases ho : connSynTimestampOffer self with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    cases stamps with
    | none => rfl
    | some p =>
      rcases p with ⟨val, echo⟩
      change (if echo = 0#u32 then ok false else _) = ok (if echo = 0#u32 then false else _)
      by_cases hz : echo = 0#u32
      · simp [hz]
      · obtain ⟨wUna, unaWire, _⟩ := wire_exists self.incarnation.retrans.una_since
        obtain ⟨nowU, nowRead, hNowTs⟩ := tx_tsval_spec iR iM eR eM self
        simp only [hz, ↓reduceIte, unaWire, nowRead, lift, bind_ok]
        apply congrArg ok
        let firstU := core.num.U32.wrapping_add wUna self.incarnation.send_cold.ts_offset
        let diffEcho := core.num.U32.wrapping_sub echo firstU
        let diffNow := core.num.U32.wrapping_sub nowU firstU
        have hFirst := timestamp_word_eq self.incarnation.send_cold.ts_offset unaWire
        have hDiffEcho : UInt32.ofNat diffEcho.val =
            UInt32.ofNat echo.val -
              (UInt32.ofNat self.incarnation.retrans.una_since.val +
                UInt32.ofNat self.incarnation.send_cold.ts_offset.val) := by
          rw [wrapping_sub_to_uint32, hFirst]
        have hDiffNow : UInt32.ofNat diffNow.val =
            UInt32.ofNat self.now.val - UInt32.ofNat self.incarnation.retrans.una_since.val := by
          rw [wrapping_sub_to_uint32, hNowTs, hFirst, uint32_add_sub_cancel]
        change decide (diffNow.val < diffEcho.val) =
          decide (UInt32.ofNat self.now.val - UInt32.ofNat self.incarnation.retrans.una_since.val <
            UInt32.ofNat echo.val -
              (UInt32.ofNat self.incarnation.retrans.una_since.val +
                UInt32.ofNat self.incarnation.send_cold.ts_offset.val))
        rw [← hDiffNow, ← hDiffEcho]
        have hde : diffEcho.val < 4294967296 := diffEcho.hBounds
        have hdn : diffNow.val < 4294967296 := diffNow.hBounds
        have hlt_iff : diffNow.val < diffEcho.val ↔
            UInt32.ofNat diffNow.val < UInt32.ofNat diffEcho.val := by
          rw [UInt32.lt_iff_toNat_lt]
          simp only [UInt32.toNat_ofNat']
          rw [Nat.mod_eq_of_lt hdn, Nat.mod_eq_of_lt hde]
        exact decide_eq_decide.mpr hlt_iff

/-- Changing `owes` does not change `echoesUnsent`. -/
theorem echoesUnsent_with_owes {B E : Type} (self : conn.Conn B E) (o : Bool)
    (stamps : Option (U32 × U32)) :
    echoesUnsent { self with owes := o } stamps = echoesUnsent self stamps := rfl

end TcpEffect
