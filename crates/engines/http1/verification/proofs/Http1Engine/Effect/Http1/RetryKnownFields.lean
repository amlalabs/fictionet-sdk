import Http1Engine.Effect.Http1.RetryTe
import Http1BridgeSendRange
import Http1SendDate
import Http1SendTokenList

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send Http1Rfc

set_option autoImplicit false

namespace Http1EnginePorts.Sender

/-- Both endpoints of a value come from a row. Even a failed range
lookup gives a slice short enough to describe with a single row. -/
private theorem value_size (h : Headers) (i : Usize) :
    ∃ v, Headers.value h i = ok v ∧ v.val.length < 2 ^ 32 := by
  simp only [Headers.value, Http1BridgeLines.row_spec, lift, bind_ok]
  generalize (h.rows.val[i.val]?.getD http1.lines.Row.EMPTY) = row
  obtain ⟨_, run, length⟩ := part_spec h.bytes (UScalar.cast .Usize row.value_start)
    (UScalar.cast .Usize row.value_end)
  refine ⟨_, run, ?_⟩
  rw [length, Http1Bridge.range, Head.cast32]
  split
  · rw [List.length_drop, List.length_take]
    scalar_tac
  · decide

private theorem known (nm v : Slice U8) (small : v.val.length < 2 ^ 32) :
    ∃ b, http1.send.known_field nm v = ok b := by
  obtain ⟨row, make, joined⟩ := SendTokenList.single_row_joined v small
  have expect := Field.expect_spec v row.to_slice 1#usize (some (sb v)) joined true
  have bound : (sb v).length ≤ Usize.max := by
    rw [sb, Http1ChunkLine.specBytes_length]
    scalar_tac
  obtain ⟨_, transfer, _⟩ := Field.transfer_encoding_spec v row.to_slice 1#usize _ joined bound true
  obtain ⟨_, port, _⟩ := port_spec v 0#usize
  obtain ⟨⟨_, _, _⟩, te⟩ := Te.returns v false (Array.to_slice (Std.Array.empty U8))
  unfold http1.send.known_field
  simp only [lift, bind_ok, same_spec, te, uncurry_apply_pair, host_value_spec,
    SendDate.imf_fixdate_spec, SendTokenList.token_list_spec v small, make, expect, media_type_spec,
    Range.content_range_spec, core.slice.Slice.is_empty, port, transfer]
  split <;> repeat' first | exact ⟨_, rfl⟩ | split

private theorem check (h : Headers) (i : Usize) (valid : Bool) :
    ∃ b, http1.send.fields_ok_loop h.bytes h.rows h.count h.section i valid = ok b := by
  rw [http1.send.fields_ok_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨nm, read⟩ := name_returns h i
    obtain ⟨v, value, small⟩ := value_size h i
    obtain ⟨good, checked⟩ := known nm v small
    obtain ⟨j, inc, size⟩ := usize_add_ok i 1#usize (by scalar_tac)
    have next := check h j good
    cases h
    simp only [read, value, checked, inc, bind_ok]
    exact next
  · exact ⟨_, rfl⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

theorem fields_ok (h : Headers) : ∃ b, http1.send.fields_ok h = ok b :=
  check h 0#usize true

end Http1EnginePorts.Sender
