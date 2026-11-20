import IpRustTransmit4

/-! # The refusal count and the header of an IPv4 send

The refusal count detects storage beyond the unsigned counter. The header
copies the requested fields and the first forty option octets.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section SendLeaves

variable {B : Type} (bytes : B → List U8)

theorem uncountable_spec (inst : core.convert.AsRef B (Slice U8))
    (r : engine.Send B) (hin : SendIn bytes r) :
    send.uncountable inst r =
      ok (decide (2 ^ 64 ≤ 1 + (output bytes (.Refused r)).storage)) := by
  obtain ⟨src, hs, hsv⟩ := octets_addr r.source
  obtain ⟨dst, hd, hdv⟩ := octets_addr r.destination
  have sl : src.val ≤ 16 := by rw [hsv, length_addr]; split <;> omega
  have dl : dst.val ≤ 16 := by rw [hdv, length_addr]; split <;> omega
  obtain ⟨one, h1, h1v⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := src)
    (by scalar_tac))
  obtain ⟨fixed, hf, hfv⟩ := ok_of_spec (U64.add_spec (x := one) (y := dst)
    (by scalar_tac))
  obtain ⟨payload, hp, hpv⟩ := held_len bytes inst r.payload hin.2
  have maxv : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  obtain ⟨room, hr, hrv⟩ := ok_of_spec (U64.sub_spec
    (x := core.num.U64.MAX) (y := fixed) (by rw [maxv]; scalar_tac))
  have fixedv : fixed.val = 1 + src.val + dst.val := by scalar_tac
  have roomv : room.val = 2 ^ 64 - 1 - fixed.val := by rw [hrv.1, maxv]
  unfold send.uncountable
  rw [hs, bind_ok, h1, bind_ok, hd, bind_ok, hf, bind_ok, hp, bind_ok, hr, bind_ok]
  rw [refused_storage_eq]
  by_cases big : payload > room
  · rw [ite_yes big]
    have bigv := (UScalar.lt_equiv _ _).mp big
    have overflow : 2 ^ 64 ≤ 1 + ((addr r.source).length + (addr r.destination).length +
        (held bytes r.options).length + (held bytes r.payload).length) := by omega
    simp only [overflow, decide_true]
  · rw [ite_no big]
    have small : payload.val ≤ room.val := by
      have := mt (UScalar.lt_equiv room payload).mpr big
      omega
    obtain ⟨opts, ho, hov⟩ := held_len bytes inst r.options hin.1
    obtain ⟨left, hl, hlv⟩ := ok_of_spec (U64.sub_spec (x := room) (y := payload) small)
    rw [ho, bind_ok, hl, bind_ok]
    have lv : left.val = room.val - payload.val := hlv.1
    by_cases more : opts > left
    · have morev := (UScalar.lt_equiv _ _).mp more
      have total : 2 ^ 64 ≤ 1 + ((addr r.source).length + (addr r.destination).length +
          (held bytes r.options).length + (held bytes r.payload).length) := by omega
      simp only [more, total, decide_true]
    · have morev := mt (UScalar.lt_equiv left opts).mpr more
      have total : ¬ 2 ^ 64 ≤ 1 + ((addr r.source).length + (addr r.destination).length +
          (held bytes r.options).length + (held bytes r.payload).length) := by omega
      simp only [more, total, decide_false]

theorem options_of_loop_spec (sl : Slice U8) (len : Usize)
    (bound : len.val ≤ 40) (inside : len.val ≤ sl.val.length) :
    ∀ n (k : Usize) (out : Array U8 40#usize), len.val - k.val = n →
      k.val ≤ len.val → (∀ j < k.val, out.val[j]? = sl.val[j]?) →
      ∃ a, send.options_of_loop sl out len k = ok a ∧
        a.val.take len.val = sl.val.take len.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k out hn kle copied
    unfold send.options_of_loop
    by_cases go : k < len
    · rw [ite_yes go]
      have kv : k.val < len.val := (UScalar.lt_equiv _ _).mp go
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Slice.index_usize_spec sl k (by
        simp only [Slice.length]; omega))
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec out k v (by scalar_tac))
      obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec
        (x := k) (y := 1#usize) (by scalar_tac))
      have nv : next.val = k.val + 1 := by scalar_tac
      rw [hv, bind_ok, ha, bind_ok, hnext, bind_ok]
      apply ih (len.val - next.val) (by omega) next a rfl (by omega)
      intro j hj
      rw [hav, Array.set_val_eq]
      by_cases eq : j = k.val
      · subst j
        rw [List.getElem?_set_self (l := out.val) (i := k.val) (a := v)
          (by have := out.property; scalar_tac)]
        rw [hvv]
        simp only [List.getElem?_eq_getElem (by omega : k.val < sl.val.length)]
      · rw [List.getElem?_set_ne (Ne.symm eq)]
        exact copied j (by omega)
    · rw [ite_no go]
      have stop : k.val = len.val := by
        have := mt (UScalar.lt_equiv k len).mpr go
        omega
      refine ⟨out, rfl, ?_⟩
      apply List.ext_getElem?
      intro j
      by_cases jl : j < len.val
      · simp only [List.getElem?_take, jl, ↓reduceIte]
        exact copied j (by omega)
      · simp only [List.getElem?_take, jl, ↓reduceIte]

theorem options_of_spec (sl : Slice U8) :
    ∃ a len, send.options_of sl = ok (a, len) ∧ len.val ≤ 40 ∧
      a.val.take len.val = sl.val.take 40 := by
  unfold send.options_of
  dsimp only
  by_cases small : Slice.len sl < 40#usize
  · rw [ite_yes small, bind_ok]
    have lt : (Slice.len sl).val < 40 := by scalar_tac
    obtain ⟨a, ha, hav⟩ := options_of_loop_spec sl (Slice.len sl) (by omega)
      (by simp [Slice.len]) _ 0#usize (Array.repeat 40#usize 0#u8) rfl
      (by scalar_tac) (by simp)
    refine ⟨a, Slice.len sl, by rw [ha, bind_ok], by omega, ?_⟩
    rw [hav]
    simp only [Slice.len_val, Slice.length]
    rw [List.take_length, List.take_of_length_le (by
      simp only [Slice.len_val, Slice.length] at lt; omega)]
  · rw [ite_no small, bind_ok]
    have ge : 40 ≤ sl.val.length := by
      have := mt (UScalar.lt_equiv (Slice.len sl) 40#usize).mpr small
      simp only [Slice.len] at this
      scalar_tac
    obtain ⟨a, ha, hav⟩ := options_of_loop_spec sl 40#usize (by scalar_tac) ge
      _ 0#usize (Array.repeat 40#usize 0#u8) rfl (by scalar_tac) (by simp)
    exact ⟨a, 40#usize, by rw [ha, bind_ok], by scalar_tac, hav⟩

theorem head_of4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (r : engine.Send B) (hin : SendIn bytes r)
    (dst : U32) (hd : r.destination = .V4 dst) (id : U16) (draws : U32) :
    ∃ h, send.Ip.head_of inst s r id draws = ok h ∧ h.source = r.source ∧
      h.destination = r.destination ∧ h.protocol = r.protocol ∧ h.tos = r.tos ∧
      h.hop_limit = r.hop_limit.getD s.ttl ∧ h.dont_fragment = r.dont_fragment ∧
      h.id = id ∧ h.draws = draws ∧ h.options_len.val ≤ 40 ∧
      octets (h.options.val.take h.options_len.val) = (held bytes r.options).take 40 := by
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws r.options hin.1
  obtain ⟨a, len, ha, bound, hav⟩ := options_of_spec sl
  have opts : octets (a.val.take len.val) = (held bytes r.options).take 40 := by
    rw [hav, ← hslv]
    simp only [octets, List.map_take]
  unfold send.Ip.head_of
  rw [hd]
  simp only [fictionet_core.endpoints.Address.is_v6, bind_ok, hsl, ha, Bool.false_or]
  cases r.hop_limit with
  | none =>
    refine ⟨⟨r.source, .V4 dst, r.protocol, r.tos, s.ttl, r.dont_fragment,
      id, draws, a, len, .None⟩, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, bound, opts⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      rfl
    · simp only [Option.getD_none]
  | some v =>
    refine ⟨⟨r.source, .V4 dst, r.protocol, r.tos, v, r.dont_fragment,
      id, draws, a, len, .None⟩, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, bound, opts⟩
    · simp only [bind_ok]
      rfl
    · simp only [Option.getD_some]

end SendLeaves

end IpRust

#print axioms IpRust.uncountable_spec
#print axioms IpRust.options_of_loop_spec
#print axioms IpRust.options_of_spec
#print axioms IpRust.head_of4_spec
