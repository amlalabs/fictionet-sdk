module

public import QpackProofs.Effect.Fill
public import QpackProofs.Lemmas.TableView
import all FictionetProtoQpack.Groups.decoder_ring_pair

@[expose] public section

set_option autoImplicit false

/-! # Dynamic entries on the ring

`ring_pair t newer` names the octets of the entry `newer` places before the
newest (RFC 9204 sections 3.2.4 to 3.2.6 count from the newest), through the
ring table's own specs (`HpackRefines.table_len_spec`, `table_row_spec`,
`table_value_start_spec`). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

theorem name_le_of_mem {t : fictionet_proto_hpack.table.Table O R} {es : List Hpack.Field}
    {e : Hpack.Field} (h : HpackRefines.TableHolds t es) (he : e ∈ es) :
    e.name.length ≤ (so.view t.octets).length ∧ e.value.length ≤ (so.view t.octets).length := by
  have hs := HpackRefines.entrySize_le_of_mem he
  have hf := h.fits
  simp only [Hpack.entrySize] at hs
  constructor <;> omega

theorem ring_pair_spec (wire : List U8) (t : fictionet_proto_hpack.table.Table O R)
    (es : List Hpack.Field) (h : HpackRefines.TableHolds t es) (newer : U64) :
    ∃ r, decoder.ring_pair so.r so.m sr.r sr.m t newer = ok r ∧
      match r with
      | none => es.length ≤ newer.val
      | some p => ∃ e, es[newer.val]? = some e ∧ PieceHolds wire t p.name e.name ∧
          PieceHolds wire t p.value e.value := by
  unfold decoder.ring_pair
  obtain ⟨n, hn, hnv⟩ := ok_of_spec (HpackRefines.table_len_spec h)
  simp only [hn, bind_ok]
  have hc : (UScalar.cast .U64 n).val = n.val := by
    simp only [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := usize_lt n
    simp only [UScalarTy.numBits]; omega
  simp only [lift, bind_ok]
  by_cases big : newer >= UScalar.cast .U64 n
  · simp only [big, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    have := (UScalar.le_equiv _ _).mp big
    omega
  · simp only [big, ↓reduceIte]
    have small : newer.val < n.val := by
      have : ¬ (UScalar.cast .U64 n).val ≤ newer.val := fun x => big ((UScalar.le_equiv _ _).mpr x)
      omega
    have hi : (UScalar.cast .Usize newer).val = newer.val := by
      simp only [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := n.hmax
      scalar_tac
    obtain ⟨o, ho, hov⟩ := ok_of_spec (HpackRefines.table_row_spec h (UScalar.cast .Usize newer))
    simp only [ho, bind_ok]
    rw [hi] at hov
    rcases hov with ⟨hle, rfl⟩ | hsome
    · omega
    · obtain ⟨row, e, ho_eq, htail⟩ := hsome
      subst ho_eq
      have he := htail.1
      have hr := htail.2
      have hmem : e ∈ es := List.mem_of_getElem? he
      obtain ⟨vs⟩ := HpackRefines.table_value_start_spec h hr hmem
      simp only [vs.eq, bind_ok]
      obtain ⟨hlen1, hlen2⟩ := name_le_of_mem h hmem
      have pos : 0 < (so.view t.octets).length := by
        have := HpackRefines.entrySize_le_of_mem hmem
        have := h.fits
        simp only [Hpack.entrySize] at *
        omega
      refine ⟨_, rfl, ?_⟩
      exists e
      refine ⟨he, ?_, ?_⟩
      · exact ⟨hr.2.2.1 pos, by rw [hr.1]; exact hlen1, vs.name_eq⟩
      · exact ⟨vs.in_bounds pos, by rw [hr.2.1]; exact hlen2, vs.value_eq⟩

end QpackRefines
