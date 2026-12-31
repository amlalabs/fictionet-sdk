import DhcpEngine.Lemmas.Server.Select.Items
import DhcpEncodeValidate
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Select.EntriesMax

/-! # `select::Draft::push`, the one place proofs read it

`Draft::push draft code value`: with an entry free and room for the value,
the pair is appended; otherwise nothing changes.

Form: straight-line (one outcome, a `Bool` for whether the option fit).
`push_spec` states its answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerDraft

private theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (h : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    by_cases hj : j < i
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take]
      rw [List.getElem_set_ne (by omega)]
    · have hji : j = i := by omega
      subst hji
      rw [List.getElem_append_right (by simp)]
      simp [List.getElem_take]

/-- `Draft::push`: with an entry and room for the value, the pair is
appended; otherwise nothing changes. -/
theorem push_spec (d : server.select.Draft) (code : U8) (v : Slice U8) (hd : DraftOk d) :
    ∃ d', server.select.Draft.push d code v =
        ok (decide (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548), d') ∧
      DraftOk d' ∧
      itemsOf d' = (if d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548
        then itemsOf d ++ [(code, v.val)] else itemsOf d) ∧
      (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548 →
        d'.count.val = d.count.val + 1 ∧ d'.used.val = d.used.val + v.val.length) := by
  have hE : server.select.ENTRIES_MAX.val = 160 := DhcpServerEffect.ENTRIES_MAX_val
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := DhcpServerEffect.REPLY_BYTES_MAX_val
  have hvl := values_length d
  have hel := entries_length d
  have hroom := hd.room
  have hcnt := hd.count
  have hmax := DhcpEncode.usize_max_ge_2_32
  have hlen : (Slice.len v).val = v.val.length := by simp
  unfold server.select.Draft.push
  by_cases hc : d.count.val < 160
  · have h1 : ¬ (d.count >= server.select.ENTRIES_MAX) := by
      change ¬ (server.select.ENTRIES_MAX.val ≤ d.count.val); omega
    simp only [h1, ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec
      (x := server.budget.REPLY_BYTES_MAX) (y := d.used) (by omega))
    have hi1' : i1.val = 548 - d.used.val := by have := hi1v.1; rw [hR] at this; omega
    simp only [hi1, bind_ok]
    by_cases hr : v.val.length + d.used.val ≤ 548
    · have h2 : ¬ (Slice.len v > i1) := by
        change ¬ (i1.val < (Slice.len v).val); omega
      simp only [h2, ↓reduceIte]
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec
        (x := d.used) (y := Slice.len v) (by omega))
      have hi3' : i3.val = d.used.val + v.val.length := by rw [hi3v]; omega
      simp only [hi3, bind_ok]
      obtain ⟨⟨s, back⟩, hs, hsv⟩ := Library.ok_of_spec
        (Array.index_mut_SliceIndexRangeUsizeSlice.step d.values
          { start := d.used, «end» := i3 }
          (by change d.used.val ≤ i3.val; omega) (by change i3.val ≤ (548#usize).val; simp; omega))
      obtain ⟨hsval, hslen, hback⟩ := hsv
      rw [hs, bind_ok₂]
      have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s v = ok v :=
        DhcpEncode.copy_from_slice_ok s v (by
          rw [hsval]; simp only [List.slice, List.length_take, List.length_drop]; omega)
      simp only [hcopy, bind_ok]
      -- the entry the code writes
      generalize hU : Array.update d.entries d.count _ = U
      obtain ⟨ent, hU, hent⟩ : ∃ ent : dhcp.OptionEntry, Array.update d.entries d.count ent = U ∧
          (ent.code = code ∧ ent.start = d.used ∧ ent.len = Slice.len v) :=
        ⟨_, hU, by exact ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨hec, hes, hel⟩ := hent
      subst hU
      obtain ⟨a, ha, hav⟩ := DhcpEncode.array_update_ok d.entries d.count ent
        (by change d.count.val < (160#usize).val; simp; omega)
      simp only [ha, bind_ok]
      obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.add_spec
        (x := d.count) (y := 1#usize) (by simp; omega))
      have hi7' : i7.val = d.count.val + 1 := by rw [hi7v]; simp
      simp only [hi7, bind_ok]
      have hcond : d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548 := ⟨hc, hr⟩
      have hvals : (back v).val = d.values.val.take d.used.val ++ v.val ++
          d.values.val.drop (d.used.val + v.val.length) := by
        have hb' : (back v).val = d.values.val.setSlice! d.used.val v.val := hback v
        rw [hb', DhcpEncode.setSlice_eq_append _ _ _ (by omega)]
      have htake : a.val.take i7.val = d.entries.val.take d.count.val ++ [ent] := by
        rw [hav, hi7', take_set_succ _ _ _ (by omega)]
      -- the items of the draft the code returns
      have hitems : (a.val.take i7.val).map
          (fun e => (e.code, (back v).val.slice e.start.val (e.start.val + e.len.val))) =
          itemsOf d ++ [(code, v.val)] := by
        simp only [itemsOf, htake, hec, hes, hel, List.map_append, List.map_cons, List.map_nil]
        congr 1
        · apply List.map_congr_left
          intro e he
          rw [hvals, DhcpEncode.slice_append_left _ _ _ _ _ (by omega) (hd.bounds e he)]
        · rw [hvals, hlen]
          have hmid := DhcpEncode.slice_append_mid (d.values.val.take d.used.val) v.val
            (d.values.val.drop (d.used.val + v.val.length))
          rw [List.length_take, Nat.min_eq_left (by omega)] at hmid
          rw [hmid]
      refine ⟨_, by rw [decide_eq_true hcond], ⟨?_, ?_, ?_, ?_⟩, ⟨?_, fun _ => ⟨hi7', hi3'⟩⟩⟩
      · change i7.val ≤ 160; omega
      · change i3.val ≤ 548; omega
      · change i3.val = usedOf ((a.val.take i7.val).map
          (fun e => (e.code, (back v).val.slice e.start.val (e.start.val + e.len.val))))
        rw [hitems, usedOf_append, ← hd.used, hi3']
        simp [usedOf]
      · intro e he
        change e ∈ a.val.take i7.val at he
        change e.start.val + e.len.val ≤ i3.val
        rw [htake, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · have := hd.bounds e he; omega
        · rw [hes, hel]; omega
      · rw [ite_eq_left hcond]; exact hitems
    · have h2 : Slice.len v > i1 := by
        change i1.val < (Slice.len v).val; omega
      simp only [h2, ↓reduceIte]
      have hcond : ¬ (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548) := fun h => hr h.2
      exact ⟨d, by rw [decide_eq_false hcond], hd,
          ⟨by rw [ite_eq_right hcond], fun h => absurd h hcond⟩⟩
  · have h1 : d.count >= server.select.ENTRIES_MAX := by
      change server.select.ENTRIES_MAX.val ≤ d.count.val; omega
    simp only [h1, ↓reduceIte]
    have hcond : ¬ (d.count.val < 160 ∧ v.val.length + d.used.val ≤ 548) := fun h => hc h.1
    exact ⟨d, by rw [decide_eq_false hcond], hd,
        ⟨by rw [ite_eq_right hcond], fun h => absurd h hcond⟩⟩

end DhcpServerDraft
