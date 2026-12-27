import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeUri
import Http1BridgeSend

/-! # Bridge: `send.rs`, the value cursor

`send::Cursor` reads one combined field value forward from a position. Each
theorem says where a cursor operation leaves the position, as a run of the
spec octets from the old position (`sAt`), or what it answers. These are the
steps the sender grammars (`media_type`, the TE, token and coding lists) are
built from. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes of_spec if_t if_f)

namespace Http1Bridge

/-- The spec octets of a slice from a position on (none past the end). -/
abbrev sAt (bytes : Slice U8) (p : Nat) : Http1Spec.Bytes := specBytes (bytes.val.drop p)

theorem lt_len_iff (i : Usize) (s : Slice U8) : i < Slice.len s ↔ i.val < s.val.length := by
  change i.val < (Slice.len s).val ↔ _
  simp [Slice.len]

theorem len_le_max (s : Slice U8) : s.val.length ≤ Usize.max := by scalar_tac

/-- The octets from `p` on, as `class::part bytes p len` gives them. -/
theorem range_to_end (l : List U8) (p : Nat) : range l p l.length = l.drop p := by
  unfold range
  by_cases h : p ≤ l.length
  · simp [h, List.take_length]
  · simp only [h, false_and, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]

theorem sAt_cons (bytes : Slice U8) (p : Nat) (h : p < bytes.val.length) :
    sAt bytes p = specByte (bytes.val[p]'h) :: sAt bytes (p + 1) := by
  simp only [sAt, specBytes]
  rw [← List.getElem_cons_drop h]
  rfl

theorem sAt_ge (bytes : Slice U8) (p : Nat) (h : bytes.val.length ≤ p) : sAt bytes p = [] := by
  simp [sAt, specBytes, List.drop_eq_nil_of_le h]

/-! ## `ws` -/

theorem ws_loop_spec (bytes : Slice U8) :
    ∀ (k : Nat) (c : http1.send.Cursor), bytes.val.length - c.at.val = k →
      ∃ j : Usize, http1.send.Cursor.ws_loop c bytes = ok j ∧
        j.val = c.at.val + ((sAt bytes c.at.val).takeWhile Http1Spec.isWsp).length := by
  intro k
  induction k with
  | zero =>
    intro c hk
    refine ⟨c.at, ?_, ?_⟩
    · rw [http1.send.Cursor.ws_loop]
      rw [if_f (by rw [lt_len_iff]; omega)]
    · rw [sAt_ge bytes _ (by omega)]
      simp
  | succ k ih =>
    intro c hk
    have hlt : c.at.val < bytes.val.length := by omega
    have hmax := len_le_max bytes
    rw [http1.send.Cursor.ws_loop]
    rw [if_t ((lt_len_iff _ _).mpr hlt)]
    simp only [at_lt bytes c.at hlt, bind_ok, lift, cast8_cast16, is_ws_spec]
    rw [sAt_cons bytes _ hlt]
    cases hw : Http1Spec.isWsp (specByte (bytes.val[c.at.val]'hlt)) with
    | false =>
      refine ⟨c.at, ?_, ?_⟩
      · simp
      · simp [hw]
    | true =>
      have hv : (core.num.Usize.wrapping_add c.at 1#usize).val = c.at.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨j, hj, hjv⟩ := ih { «at» := core.num.Usize.wrapping_add c.at 1#usize }
        (by simp only [hv]; omega)
      refine ⟨j, ?_, ?_⟩
      · simpa using hj
      · simp only [hv] at hjv
        rw [hjv]
        simp [hw]
        omega

/-- `Cursor::ws`: past the whitespace from the position. -/
theorem ws_spec (c : http1.send.Cursor) (bytes : Slice U8) :
    ∃ j : Usize, http1.send.Cursor.ws c bytes = ok { «at» := j } ∧
      j.val = c.at.val + ((sAt bytes c.at.val).takeWhile Http1Spec.isWsp).length := by
  obtain ⟨j, hj, hjv⟩ := ws_loop_spec bytes _ c rfl
  exact ⟨j, by rw [http1.send.Cursor.ws, hj, bind_ok], hjv⟩

/-! ## `token` -/

/-- `Cursor::token`: the tchar run from the position, and the cursor after it. -/
theorem token_spec (c : http1.send.Cursor) (bytes : Slice U8) :
    ∃ e : Usize, http1.send.Cursor.token c bytes = ok ({ start := c.at, «end» := e }, { «at» := e }) ∧
      e.val = c.at.val + ((sAt bytes c.at.val).takeWhile Http1Spec.isTchar).length := by
  unfold http1.send.Cursor.token
  obtain ⟨out, hout, houtv⟩ := part_spec bytes c.at (Slice.len bytes)
  have hlen : (Slice.len bytes).val = bytes.val.length := by simp [Slice.len]
  rw [hlen, range_to_end] at houtv
  obtain ⟨n, hn, hnv⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass _
    Http1ChunkLine.token_spec out
  rw [cnt_specBytes, houtv] at hnv
  have hmax := len_le_max bytes
  have hsum : c.at.val + n.val ≤ Usize.max := by
    by_cases h : c.at.val ≤ bytes.val.length
    · have : ((specBytes (bytes.val.drop c.at.val)).takeWhile Http1Spec.isTchar).length ≤
          (specBytes (bytes.val.drop c.at.val)).length :=
        List.IsPrefix.length_le (List.takeWhile_prefix _)
      rw [Http1ChunkLine.specBytes_length, List.length_drop] at this
      omega
    · rw [List.drop_eq_nil_of_le (by omega)] at hnv
      simp [specBytes] at hnv
      have : c.at.val ≤ Usize.max := by scalar_tac
      omega
  refine ⟨core.num.Usize.wrapping_add c.at n, ?_, ?_⟩
  · simp only [hout, hn, bind_ok, lift]
  · rw [wadd_val _ _ hsum, hnv]

#print axioms ws_spec
#print axioms token_spec

end Http1Bridge
