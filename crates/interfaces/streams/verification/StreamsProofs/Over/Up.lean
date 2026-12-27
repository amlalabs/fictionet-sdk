module
public import StreamsProofs.Over.Basics
import all Aeneas.Std.Primitives
import all FictionetCore.Groups.byte_stream_octets_Octets_bytes
import all FictionetCore.Groups.byte_stream_octets_Octets_new
import all FictionetCore.Groups.piece_Piece_Insts_CoreConvertAsRefSliceU8_as_ref
import all FictionetCore.Groups.piece_Piece_new
import all FictionetInterfaceStreams.Groups.over_Over_cut
import all FictionetInterfaceStreams.Groups.over_Over_end
import all FictionetInterfaceStreams.Groups.over_Over_piece
import all FictionetInterfaceStreams.Groups.over_Over_report
import all FictionetInterfaceStreams.Groups.over_Over_report_finish
import all FictionetInterfaceStreams.Groups.over_Over_report_gone
@[expose] public section

/-! # `Over::up`, function by function

`up` hands the user one event per call: the next ready piece (`piece`: the
first ready octets, at most `segment`, in the world's buffer, RECEIVEd),
else the end once (`end`), else what became of the stream (`report`). -/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_interface_streams
open fictionet_interface_byte_stream (Event Command Control ReceiveEnd Failure)
open Machines.Streams

namespace Streams.Over

theorem mem_tagged {e : Side} {op : Op} {ops : List Op} : (e, op) ∈ tagged e ops ↔ op ∈ ops := by
  simp [tagged]

theorem tagged_side {e : Side} {ops : List Op} : ∀ x ∈ tagged e ops, x.1 = e := by
  intro x hx
  simp only [tagged, List.mem_map] at hx
  obtain ⟨op, -, rfl⟩ := hx
  rfl

section Up

variable {S B P M N T I C : Type}
  {asRef : core.convert.AsRef B (Slice U8)} {cl : core.clone.Clone B}
  {ip : InPlace P S N} {cs : Calls P S Unit T I C} {en : over.Ending N} {mk : over.Make M B}

theorem index_to_ok {s r : Slice U8} {n : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := n } = ok r) : r.val = s.val.take n.val := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · rw [← Result.ok_injective h]
    simp
  · exact absurd h fail_not_ok

theorem cut_ok (hmk : MakeLaw asRef mk) {o : over.Over S B} {p : P} {m m' : M}
    {res : Option (B × Usize)}
    (h : over.Over.cut asRef cl ip mk o p m = ok (res, m')) :
    ∃ a b, ip.readable p o.slot = ok (a, b) ∧ ∀ buf count, res = some (buf, count) →
      count.val ≤ (ready a b).length ∧
      ∃ s, asRef.as_ref buf = ok s ∧ s.val = (ready a b).take count.val := by
  unfold over.Over.cut at h
  obtain ⟨⟨a, b⟩, hrd, h⟩ := bind_ok_inv h
  refine ⟨a, b, hrd, ?_⟩
  intro buf count hres
  obtain ⟨total, htot, h⟩ := bind_ok_inv h
  have htot := add_ok htot
  obtain ⟨cnt, hcnt, h⟩ := bind_ok_inv h
  have hle : cnt.val ≤ total.val := by
    split at hcnt <;> simp only [Result.ok.injEq] at hcnt <;> subst hcnt
    · exact Nat.le_refl _
    · rename_i hlt; simp only [UScalar.lt_equiv] at hlt; omega
  simp only [Slice.len_val, Slice.length] at htot
  split at h
  · obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← h1] at hres
    cases hres
  · obtain ⟨⟨m₁, bufo⟩, hmake, h⟩ := bind_ok_inv h
    cases bufo with
    | none =>
      obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [← h1] at hres
      cases hres
    | some bytes =>
      obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [← h1] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      refine ⟨by simp only [ready, List.length_append]; omega, ?_⟩
      split at hmake
      · rename_i hfit
        simp only [UScalar.le_equiv, Slice.len_val] at hfit
        obtain ⟨s₁, hs₁, hmake⟩ := bind_ok_inv hmake
        obtain ⟨s₂, hs₂, hmake⟩ := bind_ok_inv hmake
        obtain ⟨⟨bo, m₂⟩, hmk', hmake⟩ := bind_ok_inv hmake
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hmake)
        obtain ⟨sl, hsl, hval⟩ := hmk _ _ _ _ _ hmk'
        refine ⟨sl, hsl, ?_⟩
        rw [hval, index_to_ok hs₁, index_to_ok hs₂, ready, List.take_append_of_le_length hfit]
        simp
      · rename_i hfit
        simp only [UScalar.le_equiv, Slice.len_val, Slice.length, not_le] at hfit
        obtain ⟨i₄, hi₄, hmake⟩ := bind_ok_inv hmake
        have hi₄ := sub_ok hi₄
        simp only [Slice.len_val, Slice.length] at hi₄
        obtain ⟨s₂, hs₂, hmake⟩ := bind_ok_inv hmake
        obtain ⟨⟨bo, m₂⟩, hmk', hmake⟩ := bind_ok_inv hmake
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hmake)
        obtain ⟨sl, hsl, hval⟩ := hmk _ _ _ _ _ hmk'
        refine ⟨sl, hsl, ?_⟩
        rw [hval, index_to_ok hs₂, ready, List.take_append, List.take_of_length_le (l := a.val) (by omega)]
        congr 2
        omega

theorem new_reads {buf : B} {s : Slice U8} (hs : asRef.as_ref buf = ok s)
    {o₁ : fictionet_core.byte_stream.octets.Octets B}
    (h : fictionet_core.byte_stream.octets.Octets.new asRef buf = ok o₁) : Reads asRef o₁ s.val := by
  unfold fictionet_core.byte_stream.octets.Octets.new at h
  obtain ⟨pc, hpc, h⟩ := bind_ok_inv h
  unfold fictionet_core.piece.Piece.new at hpc
  obtain ⟨s', hs', hpc⟩ := bind_ok_inv hpc
  rw [hs] at hs'
  cases Result.ok_injective hs'
  cases Result.ok_injective hpc
  cases Result.ok_injective h
  refine ⟨s, ?_, rfl⟩
  unfold fictionet_core.byte_stream.octets.Octets.bytes
    fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref
  simp only [hs, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  simp


/-- One piece: the octets the provider RECEIVEd at the slot are exactly the
octets of the `Data` event handed up, if any; a piece is only ever `Data`. -/
theorem piece_ok (hmk : MakeLaw asRef mk) {side : S → Side} {p₀ : P}
    {o : over.Over S B} {p p' : P} {m m' : M} {now : fictionet_core.Time}
    {ev : Option (Event B)} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.piece asRef cl ip cs mk o p m now = ok (ev, p', m')) :
    ∃ ops, Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) ops) ∧
      DataOf asRef (ev.toList.map .fed) (received ops) ∧
      (∀ e, ev = some e → ∃ sp, e = .Data sp) ∧ (∀ op ∈ ops, ∃ os, op = .receive os) := by
  have none_done : ∀ {p'' : P}, Reached ip cs side (Ends en) p₀ p'' log → ev = none →
      ∃ ops, Reached ip cs side (Ends en) p₀ p'' (log ++ tagged (side o.slot) ops) ∧
        DataOf asRef (ev.toList.map .fed) (received ops) ∧
        (∀ e, ev = some e → ∃ sp, e = .Data sp) ∧ (∀ op ∈ ops, ∃ os, op = .receive os) := by
    intro p'' hr' hev
    subst hev
    exact ⟨[], by simpa using hr', by simpa using (DataOf.nil (asRef := asRef)), by simp, by simp⟩
  unfold over.Over.piece at h
  obtain ⟨⟨res, m₁⟩, hcut, h⟩ := bind_ok_inv h
  obtain ⟨a, b, hrd, hcut⟩ := cut_ok hmk hcut
  cases res with
  | none =>
    obtain ⟨hev, rfl, -⟩ := by simpa using (Result.ok_injective h)
    exact none_done hr hev.symm
  | some bc =>
    obtain ⟨bytes, cnt⟩ := bc
    obtain ⟨hle, sl, hsl, hval⟩ := hcut bytes cnt rfl
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hi := lift_ok hi
    obtain ⟨⟨answer, p₁⟩, hcall, h⟩ := bind_ok_inv h
    obtain ⟨b₁, hb₁, h⟩ := bind_ok_inv h
    cases answer with
    | Taken =>
      have hb₁ := Result.ok_injective hb₁
      subst hb₁
      simp only [ite_true] at h
      obtain ⟨o₁, ho₁, h⟩ := bind_ok_inv h
      obtain ⟨hev, rfl, -⟩ := by simpa using (Result.ok_injective h)
      subst hev hi
      have hn : (UScalar.cast UScalarTy.U64 cnt).val = cnt.val := cast_u64 cnt
      refine ⟨[.receive ((ready a b).take cnt.val)], ?_, ?_, fun e he => ⟨o₁, by cases he; rfl⟩,
        by simp⟩
      · have := Reached.receive (n := UScalar.cast UScalarTy.U64 cnt) hr hrd (by rw [hn]; exact hle)
          hcall
        simpa [tagged, hn] using this
      · have := DataOf.data (new_reads hsl ho₁) (DataOf.nil (asRef := asRef))
        simpa [hval] using this
    | Waits t =>
      have hb₁ := Result.ok_injective hb₁
      subst hb₁
      obtain ⟨hev, rfl, -⟩ := by simpa using (Result.ok_injective h)
      exact none_done (Reached.untaken hr hcall (by simp)) hev.symm
    | Gone e =>
      have hb₁ := Result.ok_injective hb₁
      subst hb₁
      obtain ⟨hev, rfl, -⟩ := by simpa using (Result.ok_injective h)
      exact none_done (Reached.untaken hr hcall (by simp)) hev.symm
    | Refused e =>
      have hb₁ := Result.ok_injective hb₁
      subst hb₁
      obtain ⟨hev, rfl, -⟩ := by simpa using (Result.ok_injective h)
      exact none_done (Reached.untaken hr hcall (by simp)) hev.symm

/-- The end: handed up as `Ended` exactly when the provider's run logs the
end at the slot (STATUS says the receiving direction ended, nothing ready). -/
theorem end_ok {side : S → Side} {p₀ : P} {o o' : over.Over S B} {p : P}
    {ev : Option (Event B)} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.end asRef cl ip en o p = ok (ev, o')) :
    o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control ∧
    ∃ ops, Reached ip cs side (Ends en) p₀ p (log ++ tagged (side o.slot) ops) ∧
      ((ops = [] ∧ ev = none) ∨ (ops = [.ended] ∧ ∃ e, ev = some (.Ended e))) := by
  have nothing : o' = o → ev = none → o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧
      o'.control = o.control ∧
      ∃ ops, Reached ip cs side (Ends en) p₀ p (log ++ tagged (side o.slot) ops) ∧
        ((ops = [] ∧ ev = none) ∨ (ops = [.ended] ∧ ∃ e, ev = some (.Ended e))) := by
    rintro rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, [], by simpa using hr, .inl ⟨rfl, rfl⟩⟩
  unfold over.Over.end at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_ok_inv h
    obtain ⟨ended, hended, h⟩ := bind_ok_inv h
    split at h
    · rename_i hended'
      subst hended'
      obtain ⟨⟨a, c⟩, hrd, h⟩ := bind_ok_inv h
      obtain ⟨i₂, hi₂, h⟩ := bind_ok_inv h
      have hi₂ := add_ok hi₂
      split at h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
        exact nothing h2.symm h1.symm
      · rename_i hz
        have hz : i₂.val = 0 := by simpa using hz
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
        subst h1 h2
        cases st with
        | none => exact absurd (Result.ok_injective hended) (by simp)
        | some info =>
          have hready : ready a c = [] := by
            simp only [Slice.len_val, Slice.length] at hi₂
            simp only [ready, ← List.length_eq_zero_iff, List.length_append]
            omega
          refine ⟨rfl, rfl, rfl, rfl, [.ended], ?_, .inr ⟨rfl, _, rfl⟩⟩
          simpa [tagged] using Reached.ended hr hst hended hrd hready
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
      exact nothing h2.symm h1.symm
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    exact nothing h2.symm h1.symm

/-- What the adapter reports up after the end: `WriteFinished`, `Closed`
or `Failed`, never `Data` or `Ended`. -/
def Report {B : Type} (e : Event B) : Prop :=
  e = .WriteFinished ∨ e = .Closed ∨ ∃ f, e = .Failed f

theorem report_ok {o o' : over.Over S B} {p : P} {ev : Option (Event B)}
    (h : over.Over.report asRef cl ip en o p = ok (ev, o')) :
    o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control ∧
    ∀ e, ev = some e → Report e := by
  unfold over.Over.report at h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  cases st with
  | none =>
    unfold over.Over.report_gone at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, by simp⟩
    · obtain ⟨b₂, hb₂, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, fun e he => by cases he; exact .inr (.inl rfl)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, fun e he => by cases he; exact .inr (.inr ⟨_, rfl⟩)⟩
  | some info =>
    obtain ⟨q, hq, h⟩ := bind_ok_inv h
    unfold over.Over.report_finish at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b₁, hb₁, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, by simp⟩
      · split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, rfl, rfl, rfl, by simp⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, rfl, rfl, rfl, fun e he => by cases he; exact .inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, by simp⟩

end Up

end Streams.Over
