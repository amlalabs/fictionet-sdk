import FictionetLayerTcp.Groups.ring_Ring_run_at
import Library
import FictionetLayerTcp.Groups.output_Conn_copy_text

/-! # `Conn::copy_text`, the one place proofs read it

`copy_text` reads the one or two contiguous slices at `offset` from the send
ring (`Ring::run_at`) and copies them into `out` while folding them into `sum`
(`Internet::copy`).

`copy_text_effect` states both outcomes (single contiguous slice, or wrapped
two-slice copy) as `CopyTextRun`. This is the only file that unfolds
`output.Conn.copy_text`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `copy_text` answers. -/
inductive CopyTextRun (self : conn.Conn B E) (sum : fictionet_codec.checksum.Internet)
    (offset : Usize) (out : Slice U8) :
    fictionet_codec.checksum.Internet × Slice U8 → Prop
  | single {first second s s1 : Slice U8} {n1 : Usize}
      {sum1 : fictionet_codec.checksum.Internet}
      {back1 : Slice U8 → Slice U8}
      (run_at : ring.Ring.run_at iR iM self.send_buffer offset (Slice.len out) =
        ok (first, second))
      (slice1 : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := Slice.len first } =
        ok (s, back1))
      (copy1 : fictionet_codec.checksum.Internet.copy sum first s = ok (n1, sum1, s1))
      (empty : core.slice.Slice.is_empty second = ok true) :
      CopyTextRun self sum offset out (sum1, back1 s1)
  | wrapped {first second s s1 s2 s3 : Slice U8} {n1 n2 : Usize}
      {sum1 sum2 : fictionet_codec.checksum.Internet}
      {back1 back2 : Slice U8 → Slice U8}
      (run_at : ring.Ring.run_at iR iM self.send_buffer offset (Slice.len out) =
        ok (first, second))
      (slice1 : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := Slice.len first } =
        ok (s, back1))
      (copy1 : fictionet_codec.checksum.Internet.copy sum first s = ok (n1, sum1, s1))
      (nonempty : core.slice.Slice.is_empty second = ok false)
      (slice2 : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back1 s1)
        { start := Slice.len first } = ok (s2, back2))
      (copy2 : fictionet_codec.checksum.Internet.copy sum1 second s2 = ok (n2, sum2, s3)) :
      CopyTextRun self sum offset out (sum2, back2 s3)

/-- `CopyTextRun` is deterministic. -/
theorem CopyTextRun.det {self : conn.Conn B E} {sum : fictionet_codec.checksum.Internet}
    {offset : Usize} {out : Slice U8}
    {r1 r2 : fictionet_codec.checksum.Internet × Slice U8}
    (h1 : CopyTextRun iR iM self sum offset out r1)
    (h2 : CopyTextRun iR iM self sum offset out r2) : r1 = r2 := by
  match h1, h2 with
  | .single (run_at := hr1) (slice1 := hs1) (copy1 := hc1) ..,
    .single (run_at := hr2) (slice1 := hs2) (copy1 := hc2) .. =>
    rw [hr1, Result.ok.injEq, Prod.mk.injEq] at hr2
    obtain ⟨rfl, rfl⟩ := hr2
    rw [hs1, Result.ok.injEq, Prod.mk.injEq] at hs2
    obtain ⟨rfl, rfl⟩ := hs2
    rw [hc1, Result.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc2
    obtain ⟨rfl, rfl, rfl⟩ := hc2
    rfl
  | .single (run_at := hr1) (empty := he1) ..,
    .wrapped (run_at := hr2) (nonempty := he2) .. =>
    rw [hr1, Result.ok.injEq, Prod.mk.injEq] at hr2
    obtain ⟨rfl, rfl⟩ := hr2
    rw [he1, Result.ok.injEq] at he2
    cases he2
  | .wrapped (run_at := hr1) (nonempty := he1) ..,
    .single (run_at := hr2) (empty := he2) .. =>
    rw [hr1, Result.ok.injEq, Prod.mk.injEq] at hr2
    obtain ⟨rfl, rfl⟩ := hr2
    rw [he1, Result.ok.injEq] at he2
    cases he2
  | .wrapped (run_at := hr1) (slice1 := hs1) (copy1 := hc1) (slice2 := ht1) (copy2 := hd1) ..,
    .wrapped (run_at := hr2) (slice1 := hs2) (copy1 := hc2) (slice2 := ht2) (copy2 := hd2) .. =>
    rw [hr1, Result.ok.injEq, Prod.mk.injEq] at hr2
    obtain ⟨rfl, rfl⟩ := hr2
    rw [hs1, Result.ok.injEq, Prod.mk.injEq] at hs2
    obtain ⟨rfl, rfl⟩ := hs2
    rw [hc1, Result.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc2
    obtain ⟨rfl, rfl, rfl⟩ := hc2
    rw [ht1, Result.ok.injEq, Prod.mk.injEq] at ht2
    obtain ⟨rfl, rfl⟩ := ht2
    rw [hd1, Result.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at hd2
    obtain ⟨rfl, rfl, rfl⟩ := hd2
    rfl

theorem copy_text_to_run {self : conn.Conn B E} {sum : fictionet_codec.checksum.Internet}
    {offset : Usize} {out : Slice U8}
    {res : fictionet_codec.checksum.Internet × Slice U8}
    (h : output.Conn.copy_text iR iM eR eM self sum offset out = ok res) :
    CopyTextRun iR iM self sum offset out res := by
  unfold output.Conn.copy_text at h
  obtain ⟨⟨first, second⟩, hrun, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨s, back1⟩, hs1, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨n1, sum1, s1⟩, hc1, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨b, hb, h4⟩ := Library.bind_ok_inv h3
  cases b with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq] at h4
    subst h4
    exact .single hrun hs1 hc1 hb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨⟨s2, back2⟩, hs2, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨n2, sum2, s3⟩, hc2, h6⟩ := Library.bind_ok_inv h5
    have hres := Library.ok_inj h6
    subst hres
    exact .wrapped hrun hs1 hc1 hb hs2 hc2

theorem copy_text_of_run {self : conn.Conn B E} {sum : fictionet_codec.checksum.Internet}
    {offset : Usize} {out : Slice U8}
    {res : fictionet_codec.checksum.Internet × Slice U8}
    (run : CopyTextRun iR iM self sum offset out res) :
    output.Conn.copy_text iR iM eR eM self sum offset out = ok res := by
  unfold output.Conn.copy_text
  dsimp only
  match run with
  | .single (run_at := hrun) (slice1 := hs1) (copy1 := hc1) (empty := hb) =>
    rw [hrun, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hs1, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hc1, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hb, bind_ok]
    rfl
  | .wrapped (run_at := hrun) (slice1 := hs1) (copy1 := hc1) (nonempty := hb)
      (slice2 := hs2) (copy2 := hc2) =>
    rw [hrun, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hs1, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hc1, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs2, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hc2, bind_ok]
    rfl

/-- The effect lemma of `copy_text`, the only proof that unfolds it. -/
theorem copy_text_effect (self : conn.Conn B E) (sum : fictionet_codec.checksum.Internet)
    (offset : Usize) (out : Slice U8) (res : fictionet_codec.checksum.Internet × Slice U8) :
    output.Conn.copy_text iR iM eR eM self sum offset out = ok res ↔
      CopyTextRun iR iM self sum offset out res :=
  ⟨copy_text_to_run iR iM eR eM, copy_text_of_run iR iM eR eM⟩

end TcpEffect
