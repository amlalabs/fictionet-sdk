import DhcpEngine.Lemmas.Server.Select.Pick
import DhcpEngine.Effect.Server.Config.Octets
import DhcpEncodeBase

/-! # `select::pick_word`, the one place proofs read it

`pick_word ctx pick`: `word_of` the octets the pick holds, none for
`Nothing`.

Form: straight-line (one outcome). `pick_word_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerPicks DhcpServerChoice

set_option autoImplicit false

namespace DhcpServerTimerPick

/-- `pick_word` reads the octets a pick holds. -/
theorem pick_word_eq (ctx : server.select.Context) (pk : server.select.Pick)
    (hok : PickOk ctx.config pk) (v : List U8) (hv : pickBytes ctx.config ctx.binding pk = some v) :
    ∃ s : Slice U8, s.val = v ∧ server.select.pick_word ctx pk = server.select.word_of s := by
  cases pk with
  | Nothing => simp [pickBytes] at hv
  | Configured sp =>
    obtain ⟨s, hs, hsv⟩ := DhcpServerEffect.octets_eq ctx.config.values sp hok
    refine ⟨s, ?_, ?_⟩
    · simp only [pickBytes, Option.some.injEq] at hv
      rw [hsv, ← hv]
      rfl
    · simp only [server.select.pick_word]
      rw [hs, bind_ok]
  | Stored st ln =>
    have hok' : st.val + ln.val ≤ 308 := hok
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := st) (y := ln) (by
      have := DhcpEncode.usize_max_ge_2_32; omega))
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (Array.index_SliceIndexRangeUsizeSlice.step ctx.binding.octets { start := st, «end» := i }
        (by change st.val ≤ i.val; omega) (by change i.val ≤ (308#usize).val; simp; omega))
    refine ⟨s, ?_, ?_⟩
    · rw [hsv.1]
      simp only [pickBytes, Option.some.injEq] at hv
      rw [← hv, List.slice, hiv]
      simp
    · simp only [server.select.pick_word]
      rw [hi, bind_ok, hs, bind_ok]
  | Default ln b =>
    have hok' : ln.val ≤ 4 := hok
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ln } b.to_slice
        (by change ln.val ≤ b.to_slice.val.length; simp; omega))
    refine ⟨s, ?_, ?_⟩
    · rw [hsv.1]
      simp only [pickBytes, Option.some.injEq] at hv
      rw [← hv]
      simp [List.slice, Array.to_slice]
    · simp only [server.select.pick_word, Array.index_SliceIndexRangeToUsizeSlice]
      rw [hs, bind_ok]

end DhcpServerTimerPick
