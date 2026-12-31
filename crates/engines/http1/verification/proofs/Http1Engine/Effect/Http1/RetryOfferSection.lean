import Http1Engine.Effect.Http1.RetryOfferField
import Http1BridgeHeadSection
import Http1DecoderBody

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Array Row L} {f : Found}

/-- A value and its separator fit between successive positions. -/
def Packed (rows : List Row) (n limit : Nat) : Prop :=
  ∃ pos : Nat → Nat, pos n ≤ limit ∧
    ∀ i, i < n → ∃ row, rows[i]? = some row ∧ pos i + width row + 1 ≤ pos (i+1)

theorem Packed.count {rows n limit} (packed : Packed rows n limit) : n ≤ rows.length := by
  obtain ⟨_, _, held⟩ := packed
  by_contra more
  obtain ⟨_, read, _⟩ := held rows.length (by omega)
  simp at read

theorem Raw.packed {rows n limit} (raw : Raw rows n limit) : Packed rows n limit := by
  obtain ⟨pos, stop, lines⟩ := raw.placed
  refine ⟨pos, stop, ?_⟩
  intro i hi
  obtain ⟨row, read, span⟩ := lines i hi
  refine ⟨row, read, ?_⟩
  unfold width
  omega

theorem parsed {rows out : Slice Row} {count : Usize} {bytes sectionOut}
    (lim : Limits H bd) (raw : Raw rows.val count.val H.val)
    (run : http1.head.field_section bytes rows count = ok (sectionOut, out)) :
    out.val.length = rows.val.length ∧ Packed out.val count.val H.val := by
  obtain ⟨pos, stop, lines⟩ := raw.placed
  have reads : ∀ i, ∃ p : http1.field.Shape × Row, i < count.val →
      http1.field.field_line bytes (rows.val[i]?.getD Row.EMPTY) = ok p ∧
      pos i + width p.2 + 1 ≤ pos (i+1) := by
    intro i
    by_cases hi : i < count.val
    · refine (lines i hi).elim fun row facts => ?_
      refine (field bytes row (by omega) (by omega)).elim fun p props => ?_
      have len := props.2
      exact ⟨p, fun _ => ⟨by simpa [facts.1] using props.1, by omega⟩⟩
    exact ⟨(.Bad, Row.EMPTY), fun h => absurd h hi⟩
  let p i := Classical.choose (reads i)
  have spec i := Classical.choose_spec (reads i)
  have small : count.val < 2^32 := by have := lim.narrow; have := raw.size; omega
  obtain ⟨_, _, result, post⟩ := Head.field_section_spec bytes rows count
    (fun i => (p i).1) (fun i => (p i).2) raw.len small (fun i hi => (spec i hi).1)
  cases Result.ok_injective (result.symm.trans run)
  refine ⟨post.2.length, pos, stop, ?_⟩
  intro i hi
  obtain ⟨row, read, link⟩ := post.2.read i hi
  refine ⟨row, read, ?_⟩
  rw [link.1]
  exact (spec i hi).2

theorem request {rows out : Slice Row} {bytes config extent read verdict read'}
    (lim : Limits H bd) (raw : Raw rows.val s.count.val H.val)
    (run : http1.head.request_head bytes s rows config extent read = ok (verdict, out, read')) :
    out.val.length = rows.val.length ∧ Packed out.val s.count.val H.val := by
  simp only [http1.head.request_head, lift, bind_ok] at run
  iterate 5 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_eq_ok.mp run; exact ⟨rfl, raw.packed⟩
  obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_eq_ok.mp run; exact ⟨rfl, raw.packed⟩
  obtain ⟨p, step, run⟩ := bind_eq_ok.mp run
  have result := parsed lim raw (out := p.2) (sectionOut := p.1) step
  invert run <;> cases ok_eq_ok.mp run <;> exact result

end Http1EnginePorts.Offer
