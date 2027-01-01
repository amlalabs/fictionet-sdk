import FictionetLayerTcp
import RfcFormTcpInPlace
import Pool
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Effect.Ring.FreeRunsMut

/-! # Writing in the send room (`Ring::free_runs_mut`)

A caller of the in-place SEND writes its octets at the start of the free room
of the send ring, the first run then the second (`Ring::free_runs_mut`, the
runs handed back). `free_runs_write_spec` says what the storage holds after
that write, position by position, in the form `ring_write_post` reads:
the first `first` octets of the room, from `at_`, hold the start of the
octets; the next ones wrap to the start of the storage; every other octet is
as it was. `free_runs_write_held` reads it on the ring: the octets held are
the same, and with the written octets counted they are the octets held then
the octets written.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (writtenOver)

set_option autoImplicit false

namespace TcpLayerTopDataRing

open TcpLayerAcceptable (ok_of_spec)

theorem writtenOver_val (r : Slice U8) (w : List U8) :
    (writtenOver r w).val = w.take r.val.length ++ r.val.drop w.length := by
  simp [writtenOver]

theorem writtenOver_length (r : Slice U8) (w : List U8) :
    (writtenOver r w).length = r.length := by
  show (writtenOver r w).val.length = r.val.length
  rw [writtenOver_val]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem writtenOver_getElem? (r : Slice U8) (w : List U8) (i : Nat) :
    (writtenOver r w).val[i]? = if i < w.length ∧ i < r.val.length then w[i]? else r.val[i]? := by
  rw [writtenOver_val]
  split
  · rename_i hw
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
    simp [hw.2]
  · rename_i hw
    by_cases hr : i < r.val.length
    · have hle : w.length ≤ i := by omega
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      simp only [List.length_take]
      congr 1
      omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getElem?_append3 {α : Type} (A B C : List α) (p : Nat) :
    (A ++ B ++ C)[p]? =
      if p < A.length then A[p]?
      else if p < A.length + B.length then B[p - A.length]?
      else C[p - A.length - B.length]? := by
  rw [List.append_assoc]
  split
  · rename_i h1
    rw [List.getElem?_append_left h1]
  · rename_i h1
    rw [List.getElem?_append_right (by omega)]
    split
    · rename_i h2
      rw [List.getElem?_append_left (by omega)]
    · rename_i h2
      rw [List.getElem?_append_right (by omega)]

theorem split_at_mut_ok {T : Type} (s : Slice T) (n : Usize) (h : n.val ≤ s.length) :
    ∃ a b back, core.slice.Slice.split_at_mut s n = ok ((a, b), back) ∧
      a.val = s.val.take n.val ∧ b.val = s.val.drop n.val ∧
      a.length = n.val ∧ b.length = s.length - n.val ∧
      ∀ a' b', a'.length = n.val → b'.length = s.length - n.val →
        (back (a', b')).val = a'.val ++ b'.val ∧ (back (a', b')).length = s.length := by
  obtain ⟨⟨⟨a, b⟩, back⟩, hok, hp⟩ := ok_of_spec (core.slice.Slice.split_at_mut.spec s n h)
  obtain ⟨hal, hbl, hav, hbv, hback⟩ := hp
  exact ⟨a, b, back, hok, hav, hbv, hal, hbl, hback⟩

/-- What the storage holds after a caller wrote `w` at the start of the free room. -/
theorem free_runs_write_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (w : List U8) (hwf : RingWf lw r) :
    ∃ o back, ring.Ring.free_runs_mut bR bM r = ok (o, back) ∧
      (o = none → r.size.val - r.len.val = 0 ∧ back none = r) ∧
      ∀ a b, o = some (a, b) →
        let r' := back (some (writtenOver a w, writtenOver b (w.drop a.val.length)))
        r' = { r with storage := r'.storage } ∧
        0 < r.size.val ∧
        (lw.view r'.storage).length = (lw.view r.storage).length ∧
        let st := lw.view r.storage
        let at_ := (r.start.val + r.len.val) % st.length
        let cnt := min w.length (st.length - r.len.val)
        let first := min cnt (st.length - at_)
        ∀ p, p < st.length → (lw.view r'.storage).val[p]? =
          if at_ ≤ p ∧ p < at_ + first then w[p - at_]?
          else if p < cnt - first then w[first + p]?
          else st.val[p]? := by
  obtain ⟨⟨hcap, hlen, hpos, hzero⟩, stored⟩ := hwf
  rw [← stored] at hcap hlen hpos hzero ⊢
  have hcapv : (Slice.len (lw.view r.storage)).val = (lw.view r.storage).length := Slice.len_val _
  obtain ⟨room, hroom, hroomv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view r.storage)) (y := r.len) (by rw [hcapv]; exact hlen))
  rw [hcapv] at hroomv
  by_cases h0 : room = 0#usize
  · have hz : (lw.view r.storage).length - r.len.val = 0 := by
      have := congrArg UScalar.val h0
      have h00 : (0#usize).val = 0 := rfl
      omega
    exact ⟨none, fun _ => r,
      (TcpEffect.free_runs_mut_effect bR bM r _).mpr (.full (lw.as_ref r.storage) hroom h0 (fun _ => rfl)), fun _ => ⟨hz, rfl⟩, fun a b h => by cases h⟩
  have hroom_pos : 0 < room.val := by
    by_contra hc
    apply h0
    apply UScalar.eq_of_val_eq
    have h00 : (0#usize).val = 0 := rfl
    omega
  set st := lw.view r.storage with hst
  have hcap_pos : 0 < st.length := by omega
  have hst_lt : r.start.val < st.length := hpos hcap_pos
  obtain ⟨i, hi, hiv⟩ := ok_of_spec
    (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
  obtain ⟨at_, hat, hatv, hatlt⟩ := TcpEffect.wrap_mod i (Slice.len st) (by rw [hcapv]; exact hcap_pos)
    (by rw [hcapv]; omega)
  rw [hcapv] at hatv hatlt
  obtain ⟨back0, hmut0, hback0⟩ := lw.as_mut r.storage
  obtain ⟨head, tail, sab, hsp, hhv, htv, hhl, htl, hsab⟩ :=
    split_at_mut_ok st at_ (by omega)
  obtain ⟨after1, haf, hafv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len st) (y := at_) (by rw [hcapv]; omega))
  rw [hcapv] at hafv
  by_cases hle : room ≤ after1
  · have hlev : room.val ≤ after1.val := hle
    obtain ⟨first, s2, sab1, hsp1, hfv, hs2v, hfl, hs2l, hsab1⟩ :=
      split_at_mut_ok tail room (by rw [htl]; omega)
    obtain ⟨second, s3, sab2, hsp2, hsecv, hs3v, hsecl, hs3l, hsab2⟩ :=
      split_at_mut_ok head 0#usize (by simp)
    refine ⟨_, fun o => { r with storage := back0 (sab (
        sab2 ((TcpEffect.handedBack o (first, second)).2, s3),
        sab1 ((TcpEffect.handedBack o (first, second)).1, s2))) },
      (TcpEffect.free_runs_mut_effect bR bM r _).mpr (.within (lw.as_ref r.storage) hroom h0 hi hat
        hmut0 hsp haf hle hsp1 hsp2 (fun _ => rfl)), (fun h => by cases h), ?_⟩
    intro a b hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
    have h0v : (0#usize).val = 0 := rfl
    have hwa := writtenOver_length a w
    have hwb := writtenOver_length b (w.drop a.val.length)
    obtain ⟨hhead1v, hhead1l⟩ := hsab2 (writtenOver b (w.drop a.val.length)) s3
      (by rw [hwb, hsecl]) (by rw [hs3l])
    obtain ⟨htail1v, htail1l⟩ := hsab1 (writtenOver a w) s2 (by rw [hwa, hfl]) (by rw [hs2l])
    obtain ⟨hs6v, hs6l⟩ := hsab (sab2 (writtenOver b (w.drop a.val.length), s3))
      (sab1 (writtenOver a w, s2)) (by rw [hhead1l, hhl]) (by rw [htail1l, htl])
    have hview := hback0 (sab (sab2 (writtenOver b (w.drop a.val.length), s3), sab1 (writtenOver a w, s2)))
      (by rw [hs6l])
    refine ⟨rfl, hcap_pos, by dsimp only [TcpEffect.handedBack]; rw [hview, hs6l], ?_⟩
    dsimp only [TcpEffect.handedBack]
    intro p hp
    rw [hview, hs6v, hhead1v, htail1v]
    have hb0 : (writtenOver b (w.drop a.val.length)).val = [] := by
      have : (writtenOver b (w.drop a.val.length)).val.length = 0 := by
        show (writtenOver b (w.drop a.val.length)).length = 0
        rw [hwb, hsecl, h0v]
      exact List.eq_nil_of_length_eq_zero this
    have hs3eq : s3.val = st.val.take at_.val := by rw [hs3v, hhv]; simp
    have hal : a.val.length = room.val := by have := hfl; exact this
    rw [hb0, List.nil_append, hs3eq, ← List.append_assoc, getElem?_append3, writtenOver_getElem?]
    simp only [List.length_take, hs2v, htv, hfv, List.getElem?_take, List.getElem?_drop]
    have hcnt : min w.length (st.length - r.len.val) = min w.length room.val := by rw [hroomv]
    have hatm : at_.val = (r.start.val + r.len.val) % st.length := by rw [hatv, hiv]
    rw [← hatm]
    have hsl : st.val.length = st.length := rfl
    have hwol : (writtenOver a w).val.length = room.val := by
      have := hwa; rw [hfl] at this; exact this
    have hmin1 : min at_.val st.val.length = at_.val := Nat.min_eq_left (by rw [hsl]; omega)
    have hdropl : (List.drop at_.val st.val).length = st.length - at_.val := List.length_drop
    have hroom_le : room.val ≤ st.length - at_.val := by omega
    rw [hmin1, hwol, hdropl, Nat.min_eq_left hroom_le]
    have hcnt_eq : min w.length (st.length - r.len.val) = min w.length room.val := by rw [hroomv]
    have hfirst : min (min w.length room.val) (st.length - at_.val) = min w.length room.val :=
      Nat.min_eq_left (by omega)
    rw [hcnt_eq, hfirst, Nat.sub_self]
    by_cases h1 : p < at_.val
    · have hn1 : ¬ (at_.val ≤ p ∧ p < at_.val + min w.length room.val) := by omega
      have hn2 : ¬ p < 0 := by omega
      simp only [h1, ↓reduceIte, hn1, hn2]
    · have hge : at_.val ≤ p := by omega
      have hn2 : ¬ p < 0 := by omega
      by_cases h2 : p < at_.val + room.val
      · have hp2 : p - at_.val < room.val := by omega
        by_cases h3 : p - at_.val < w.length
        · have hc : at_.val ≤ p ∧ p < at_.val + min w.length room.val := ⟨hge, by omega⟩
          simp only [h1, h2, h3, hp2, and_self, ↓reduceIte, hc]
        · have hc : ¬ (at_.val ≤ p ∧ p < at_.val + min w.length room.val) := by omega
          have hp : at_.val + (p - at_.val) = p := by omega
          simp only [h1, h2, h3, hp2, false_and, ↓reduceIte, hc, hn2, hp]
      · have hc : ¬ (at_.val ≤ p ∧ p < at_.val + min w.length room.val) := by omega
        have hp : at_.val + (room.val + (p - at_.val - room.val)) = p := by omega
        simp only [h1, h2, ↓reduceIte, hc, hn2, hp]
  · have hgtv : after1.val < room.val := by have : ¬ room.val ≤ after1.val := hle; omega
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := after1) (by omega))
    obtain ⟨second, s2, sab1, hsp1, hsecv, hs2v, hsecl, hs2l, hsab1⟩ :=
      split_at_mut_ok head i1 (by rw [hhl]; omega)
    refine ⟨_, fun o => { r with storage := back0 (sab (
        sab1 ((TcpEffect.handedBack o (tail, second)).2, s2),
        (TcpEffect.handedBack o (tail, second)).1)) },
      (TcpEffect.free_runs_mut_effect bR bM r _).mpr (.around (lw.as_ref r.storage) hroom h0 hi hat
        hmut0 hsp haf hle hi1 hsp1 (fun _ => rfl)), (fun h => by cases h), ?_⟩
    intro a b hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab).symm
    have hwa := writtenOver_length a w
    have hwb := writtenOver_length b (w.drop a.val.length)
    obtain ⟨hhead1v, hhead1l⟩ := hsab1 (writtenOver b (w.drop a.val.length)) s2
      (by rw [hwb, hsecl]) (by rw [hs2l])
    obtain ⟨hs5v, hs5l⟩ := hsab (sab1 (writtenOver b (w.drop a.val.length), s2)) (writtenOver a w)
      (by rw [hhead1l, hhl]) (by rw [hwa, htl])
    have hview := hback0 (sab (sab1 (writtenOver b (w.drop a.val.length), s2), writtenOver a w))
      (by rw [hs5l])
    refine ⟨rfl, hcap_pos, by dsimp only [TcpEffect.handedBack]; rw [hview, hs5l], ?_⟩
    dsimp only [TcpEffect.handedBack]
    intro p hp
    rw [hview, hs5v, hhead1v, getElem?_append3, writtenOver_getElem?, writtenOver_getElem?]
    have hatm : at_.val = (r.start.val + r.len.val) % st.length := by rw [hatv, hiv]
    rw [← hatm]
    have hal : a.val.length = st.length - at_.val := by rw [htv]; exact List.length_drop
    have hbl : b.val.length = i1.val := hsecl
    have hs2l' : s2.val.length = at_.val - i1.val := by
      have := hs2l; rw [hhl] at this; exact this
    have hwol : (writtenOver b (w.drop a.val.length)).val.length = i1.val := by
      have := hwb; rw [hsecl] at this; exact this
    rw [hwol, hs2l', hal]
    have hcnt_eq : min w.length (st.length - r.len.val) = min w.length room.val := by rw [hroomv]
    have hfirst : min (min w.length room.val) (st.length - at_.val) = min w.length (st.length - at_.val) := by
      omega
    rw [hcnt_eq, hfirst]
    have hsl : st.val.length = st.length := rfl
    have hi1le : i1.val ≤ at_.val := by omega
    have hdl : (List.drop (st.length - at_.val) w).length = w.length - (st.length - at_.val) :=
      List.length_drop
    have hsecv' : ∀ q, q < i1.val → b.val[q]? = st.val[q]? := by
      intro q hq
      rw [hsecv, hhv, List.getElem?_take, List.getElem?_take]
      simp only [hq, ↓reduceIte, show q < at_.val by omega]
    have hs2v' : ∀ q, s2.val[q]? = (st.val.take at_.val)[i1.val + q]? := by
      intro q
      rw [hs2v, hhv, List.getElem?_drop]
    have hav' : ∀ q, a.val[q]? = st.val[at_.val + q]? := by
      intro q
      rw [htv, List.getElem?_drop]
    rw [hbl]
    have hA : 0 < st.length - at_.val := by omega
    by_cases h1 : p < i1.val
    · have hn1 : ¬ (at_.val ≤ p) := by omega
      by_cases hw : st.length - at_.val ≤ w.length
      · have hmA : min w.length (st.length - at_.val) = st.length - at_.val := Nat.min_eq_right hw
        rw [hmA, hdl]
        by_cases h2 : p < w.length - (st.length - at_.val)
        · have h3 : p < min w.length room.val - (st.length - at_.val) := by omega
          simp only [h1, h2, h3, hn1, and_self, false_and, ↓reduceIte]
          rw [List.getElem?_drop]
        · have h3 : ¬ p < min w.length room.val - (st.length - at_.val) := by omega
          simp only [h1, h2, h3, hn1, false_and, and_true, ↓reduceIte]
          exact hsecv' p h1
      · have hmA : min w.length (st.length - at_.val) = w.length := Nat.min_eq_left (by omega)
        rw [hmA, hdl]
        have h2 : ¬ p < w.length - (st.length - at_.val) := by omega
        have h3 : ¬ p < min w.length room.val - w.length := by omega
        simp only [h1, h2, h3, hn1, false_and, ↓reduceIte]
        exact hsecv' p h1
    · by_cases h4 : p < i1.val + (at_.val - i1.val)
      · have hn1 : ¬ (at_.val ≤ p) := by omega
        have h3 : ¬ p < min w.length room.val - min w.length (st.length - at_.val) := by omega
        simp only [h1, h4, h3, hn1, false_and, ↓reduceIte]
        rw [hs2v', List.getElem?_take]
        simp only [show i1.val + (p - i1.val) < at_.val by omega, ↓reduceIte]
        congr 1
        omega
      · have hge : at_.val ≤ p := by omega
        have hq : p - i1.val - (at_.val - i1.val) = p - at_.val := by omega
        have hqA : p - at_.val < st.length - at_.val := by omega
        have h3 : ¬ p < min w.length room.val - min w.length (st.length - at_.val) := by omega
        rw [hq]
        by_cases h5 : p - at_.val < w.length
        · have hc : p < at_.val + min w.length (st.length - at_.val) := by omega
          simp only [h1, h4, h5, hqA, hge, hc, and_self, ↓reduceIte]
        · have hc : ¬ p < at_.val + min w.length (st.length - at_.val) := by omega
          simp only [h1, h4, h5, hqA, hge, hc, h3, false_and, and_false, ↓reduceIte]
          rw [hav']
          congr 1
          omega

end TcpLayerTopDataRing
