import FictionetLayerTcp
import Library

/-! # `Conn::paws_rejects_fields`, the one place proofs read it

`paws_rejects_fields` answers whether PAWS (RFC 7323 section 5.3, R1)
rejects a segment with header flags `flags` and Timestamps option `stamps`.
A segment with RST is never rejected, nor is one on a row without
Timestamps agreed, nor one without the option. Otherwise a TSval older than
TS.Recent (`seq::lt32`) is rejected unless TS.Recent has been idle
(`seq::sub0` of the row's clock and the time it was taken) longer than
`TS_IDLE_LIMIT_MS`; a TSval not older is kept.

`paws_rejects_fields_effect` states a run as `PawsRejectsFieldsRun`. It is
the only proof that unfolds `arrive.Conn.paws_rejects_fields`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A run of `paws_rejects_fields` on `row` and its answer. -/
inductive PawsRejectsFieldsRun (row : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32)) :
    Bool → Prop
  /-- RST set: kept. -/
  | reset (readRst : arrive.has flags arrive.RST = ok true) : PawsRejectsFieldsRun row flags stamps false
  /-- No Timestamps agreed: kept. -/
  | off (readRst : arrive.has flags arrive.RST = ok false)
      (agreed : row.incarnation.agreed.stamps = .Off) : PawsRejectsFieldsRun row flags stamps false
  /-- No Timestamps option on the segment: kept. -/
  | noStamp (readRst : arrive.has flags arrive.RST = ok false)
      (agreed : row.incarnation.agreed.stamps = .On) (absent : stamps = Option.none) :
      PawsRejectsFieldsRun row flags stamps false
  /-- TSval not older than TS.Recent: kept. -/
  | notOlder {value echo : U32} (readRst : arrive.has flags arrive.RST = ok false)
      (agreed : row.incarnation.agreed.stamps = .On) (stamp : stamps = some (value, echo))
      (lt32 : seq.lt32 value row.incarnation.ts_recent = ok false) :
      PawsRejectsFieldsRun row flags stamps false
  /-- TSval older than TS.Recent: rejected unless TS.Recent is idle past the limit. -/
  | older {value echo : U32} {elapsed bound : U64} (readRst : arrive.has flags arrive.RST = ok false)
      (agreed : row.incarnation.agreed.stamps = .On) (stamp : stamps = some (value, echo))
      (lt32 : seq.lt32 value row.incarnation.ts_recent = ok true)
      (sub0 : seq.sub0 row.now row.incarnation.recv_cold.ts_recent_at = ok elapsed)
      (limit : arrive.TS_IDLE_LIMIT_MS = ok bound) :
      PawsRejectsFieldsRun row flags stamps (decide (elapsed ≤ bound))

theorem paws_rejects_fields_to_run {row : conn.Conn B E} {flags : U8}
    {stamps : Option (U32 × U32)} {rejects : Bool}
    (h : arrive.Conn.paws_rejects_fields iR iM eR eM row flags stamps = ok rejects) :
    PawsRejectsFieldsRun row flags stamps rejects := by
  unfold arrive.Conn.paws_rejects_fields at h
  obtain ⟨rst, readRst, h⟩ := Library.bind_ok_inv h
  cases rst
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases agreed : row.incarnation.agreed.stamps
    · simp only [agreed, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      rw [← Library.ok_inj h]
      exact .off readRst agreed
    · simp only [agreed, bind_ok, ↓reduceIte] at h
      cases stamp : stamps with
      | none =>
        simp only [stamp] at h
        rw [← Library.ok_inj h]
        exact .noStamp readRst agreed rfl
      | some p =>
        obtain ⟨value, echo⟩ := p
        simp only [stamp] at h
        obtain ⟨older, lt32, h⟩ := Library.bind_ok_inv h
        cases older
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [← Library.ok_inj h]
          exact .notOlder readRst agreed rfl lt32
        · simp only [↓reduceIte] at h
          obtain ⟨elapsed, sub0, h⟩ := Library.bind_ok_inv h
          obtain ⟨bound, lim, h⟩ := Library.bind_ok_inv h
          rw [← Library.ok_inj h]
          exact .older readRst agreed rfl lt32 sub0 lim
  · simp only [↓reduceIte] at h
    rw [← Library.ok_inj h]
    exact .reset readRst

theorem paws_rejects_fields_of_run {row : conn.Conn B E} {flags : U8}
    {stamps : Option (U32 × U32)} {rejects : Bool}
    (run : PawsRejectsFieldsRun row flags stamps rejects) :
    arrive.Conn.paws_rejects_fields iR iM eR eM row flags stamps = ok rejects := by
  unfold arrive.Conn.paws_rejects_fields
  match run with
  | .reset (readRst := readRst) => simp only [readRst, bind_ok, ↓reduceIte]
  | .off (readRst := readRst) (agreed := agreed) =>
    simp only [readRst, bind_ok, Bool.false_eq_true, ↓reduceIte, agreed]
  | .noStamp (readRst := readRst) (agreed := agreed) (absent := absent) =>
    simp only [readRst, bind_ok, Bool.false_eq_true, ↓reduceIte, agreed, absent]
  | .notOlder (readRst := readRst) (agreed := agreed) (stamp := stamp) (lt32 := lt32) =>
    simp only [readRst, bind_ok, Bool.false_eq_true, ↓reduceIte, agreed, stamp, uncurry_apply_pair, lt32]
  | .older (readRst := readRst) (agreed := agreed) (stamp := stamp) (lt32 := lt32)
      (sub0 := sub0) (limit := limit) =>
    simp only [readRst, bind_ok, Bool.false_eq_true, ↓reduceIte, agreed, stamp, uncurry_apply_pair, lt32, sub0,
      limit]

/-- The effect lemma of `Conn::paws_rejects_fields`. -/
theorem paws_rejects_fields_effect (row : conn.Conn B E) (flags : U8)
    (stamps : Option (U32 × U32)) (rejects : Bool) :
    arrive.Conn.paws_rejects_fields iR iM eR eM row flags stamps = ok rejects ↔
      PawsRejectsFieldsRun row flags stamps rejects :=
  ⟨paws_rejects_fields_to_run iR iM eR eM, paws_rejects_fields_of_run iR iM eR eM⟩

end TcpEffect
