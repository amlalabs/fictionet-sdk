module
public import StreamsProofs.Over.Basics
import all Aeneas.Std.Primitives
import all Aeneas.Std.Scalar.SaturatingOps
import all FictionetInterfaceStreams.Groups.over_Over_carry_control
import all FictionetInterfaceStreams.Groups.over_Over_write_some
import all FictionetInterfaceStreams.Groups.over_copy_part
@[expose] public section

/-! # The adapter's send steps: one held write or control at a time

`Over::write_some` SENDs as much of the held write as the front of the free
room takes; `Over::carry_control` makes the CLOSE or ABORT of a held
control. `Over::down` runs them (`StreamsProofs.Over.Down`). -/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_interface_streams
open fictionet_interface_byte_stream (Event Command Control ReceiveEnd Failure)
open Machines.Streams

namespace Streams.Over

section Send

variable {S B P N T I C : Type}
  {asRef : core.convert.AsRef B (Slice U8)} {cl : core.clone.Clone B}
  {ip : InPlace P S N} {cs : Calls P S Unit T I C} {en : over.Ending N}

/-! ### The send side, function by function -/

theorem take_setSlice_zero {α : Type _} (l t : List α) (h : t.length ≤ l.length) :
    (l.setSlice! 0 t).take t.length = t := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
    Nat.min_eq_left h, List.take_length]
  exact List.take_left

theorem copy_part_ok {room bytes room₁ : Slice U8} {done count : Usize}
    (h : over.copy_part room bytes done = ok (count, room₁)) :
    room₁.length = room.length ∧ count.val ≤ room.length ∧
    (count.val ≠ 0 → done.val + count.val ≤ bytes.length) ∧
    room₁.val.take count.val = (bytes.val.drop done.val).take count.val := by
  unfold over.copy_part at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp
  · rename_i hlt
    simp only [ge_iff_le, UScalar.le_equiv, Slice.len_val, Slice.length, not_le] at hlt
    obtain ⟨left, hleft, h⟩ := bind_ok_inv h
    have hleft := sub_ok hleft
    simp only [Slice.len_val, Slice.length] at hleft
    obtain ⟨cnt, hcnt, h⟩ := bind_ok_inv h
    have hcnt : cnt.val ≤ left.val ∧ cnt.val ≤ room.val.length := by
      split at hcnt <;> cases Result.ok_injective hcnt
      · rename_i hl; simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at hl ⊢; omega
      · rename_i hl; simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, not_lt] at hl
        simp only [Slice.len_val, Slice.length]; omega
    obtain ⟨⟨s₁, back⟩, hs₁, h⟩ := bind_ok_inv h
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hs₁
    split at hs₁
    swap
    · rename_i hno; exact absurd (by simpa using hcnt.2) hno
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs₁)
    obtain ⟨i₃, hi₃, h⟩ := bind_ok_inv h
    have hi₃ := add_ok hi₃
    obtain ⟨s₂, hs₂, h⟩ := bind_ok_inv h
    simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index] at hs₂
    split at hs₂
    swap
    · rename_i hno
      exact absurd (by simp only [UScalar.le_equiv, Slice.length]; constructor <;> omega) hno
    cases Result.ok_injective hs₂
    obtain ⟨s₃, hs₃, h⟩ := bind_ok_inv h
    simp only [core.slice.Slice.copy_from_slice] at hs₃
    split at hs₃
    · cases Result.ok_injective hs₃
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hpart : (bytes.val.slice done.val i₃.val) = (bytes.val.drop done.val).take cnt.val := by
        simp only [List.slice, hi₃, Nat.add_sub_cancel_left]
      refine ⟨by simp, hcnt.2, fun _ => by simp only [Slice.length]; omega, ?_⟩
      simp only [Slice.from_val, hpart]
      have hl : ((bytes.val.drop done.val).take cnt.val).length = cnt.val := by
        simp only [List.length_take, List.length_drop]; omega
      have key := take_setSlice_zero room.val _ (show ((bytes.val.drop done.val).take cnt.val).length ≤ room.val.length by rw [hl]; exact hcnt.2)
      rw [hl] at key
      exact key
    · exact absurd hs₃ fail_not_ok

theorem bytes_det {sp : fictionet_core.byte_stream.octets.Octets B} {s s' : Slice U8}
    (h : fictionet_core.byte_stream.octets.Octets.bytes asRef sp = ok s)
    (h' : fictionet_core.byte_stream.octets.Octets.bytes asRef sp = ok s') : s = s' := by
  rw [h] at h'
  exact Result.ok_injective h'

theorem sat_sub_val (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat]
  rw [Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalar.val] at this
  omega

/-- A SEND on slot `s` the provider refused, or answered that the slot names
no stream (`Refused` or `Gone`, never `Waits`): made from a state reached
with `log` and then the first calls of `ops`, of at most as many octets as
the front of the free room the adapter was shown there
(`writable_front_mut`) and wrote in. -/
def Refused (ip : InPlace P S N) (cs : Calls P S Unit T I C) (side : S → Side)
    (en : over.Ending N) (p₀ : P) (s : S) (log : List (Side × Op)) (ops : List Op) : Prop :=
  ∃ q₀ q pre now n x c q' room room' back, pre <+: ops ∧
    Reached ip cs side (Ends en) p₀ q₀ (log ++ tagged (side s) pre) ∧
    ip.writable_front_mut q₀ s = ok (some room, back) ∧ room'.length = room.length ∧
    n.val ≤ room'.length ∧ q = back (some room') ∧
    cs.call q now s (.Send n x) = ok (c, q') ∧ ((∃ e, c = .Refused e) ∨ (∃ e, c = .Gone e))

/-- A call on slot `s` that `isCall` picks out, answered by the provider with
something other than `Waits` (`Taken`, `Gone` or `Refused`): made from a
state reached with `log` and then the first calls of `ops`. -/
def Answered (ip : InPlace P S N) (cs : Calls P S Unit T I C) (side : S → Side)
    (en : over.Ending N) (p₀ : P) (s : S) (log : List (Side × Op)) (ops : List Op)
    (isCall : Call Unit → Prop) : Prop :=
  ∃ q pre now c r q', pre <+: ops ∧
    Reached ip cs side (Ends en) p₀ q (log ++ tagged (side s) pre) ∧ isCall c ∧
    cs.call q now s c = ok (r, q') ∧ ∀ w, r ≠ .Waits w

/-- A SEND, of any count. -/
def IsSend (c : Call Unit) : Prop := ∃ n, c = .Send n ()

theorem Refused.extend {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops : List Op} (h : Refused ip cs side en p₀ s log ops) (more : List Op) :
    Refused ip cs side en p₀ s log (ops ++ more) := by
  obtain ⟨q₀, q, pre, now, n, x, c, q', room, room', back, hpre, hq, hw, hl, hn, hb, hc, hne⟩ := h
  exact ⟨q₀, q, pre, now, n, x, c, q', room, room', back, hpre.trans (List.prefix_append _ _), hq,
    hw, hl, hn, hb, hc, hne⟩

theorem Refused.shift {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops₁ ops₂ : List Op} (h : Refused ip cs side en p₀ s (log ++ tagged (side s) ops₁) ops₂) :
    Refused ip cs side en p₀ s log (ops₁ ++ ops₂) := by
  obtain ⟨q₀, q, pre, now, n, x, c, q', room, room', back, hpre, hq, hw, hl, hn, hb, hc, hne⟩ := h
  refine ⟨q₀, q, ops₁ ++ pre, now, n, x, c, q', room, room', back,
    (List.prefix_append_right_inj _).mpr hpre, ?_, hw, hl, hn, hb, hc, hne⟩
  simpa [tagged_append] using hq

theorem Answered.extend {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops : List Op} {isCall : Call Unit → Prop} (h : Answered ip cs side en p₀ s log ops isCall)
    (more : List Op) : Answered ip cs side en p₀ s log (ops ++ more) isCall := by
  obtain ⟨q, pre, now, c, r, q', hpre, hq, hc, hcall, hne⟩ := h
  exact ⟨q, pre, now, c, r, q', hpre.trans (List.prefix_append _ _), hq, hc, hcall, hne⟩

theorem Answered.shift {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops₁ ops₂ : List Op} {isCall : Call Unit → Prop}
    (h : Answered ip cs side en p₀ s (log ++ tagged (side s) ops₁) ops₂ isCall) :
    Answered ip cs side en p₀ s log (ops₁ ++ ops₂) isCall := by
  obtain ⟨q, pre, now, c, r, q', hpre, hq, hc, hcall, hne⟩ := h
  refine ⟨q, ops₁ ++ pre, now, c, r, q', (List.prefix_append_right_inj _).mpr hpre, ?_, hc, hcall,
    hne⟩
  simpa [tagged_append] using hq

/-- One step of the held write: as much of it as the front of the free
room takes, SENT. A write with nothing left is done; a SEND answered `Waits`
leaves it held; one answered `Refused` or `Gone` drops it (`Refused`). A
held write with octets left is kept as it was, and the loop stops, unless
the provider answered its SEND with something other than `Waits`
(`Answered`). -/
theorem write_some_ok {side : S → Side} {p₀ : P} {o o' : over.Over S B} {p p' : P}
    {now : fictionet_core.Time} {going : Bool} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.write_some asRef cl ip cs o p now = ok (going, o', p')) :
    o'.slot = o.slot ∧ o'.control = o.control ∧
    ∃ ops, Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) ops) ∧
      (∀ op ∈ ops, ∃ t, op = .send t) ∧
      (∀ rest, Held asRef o rest → rest ≠ [] →
        (going = false ∧ o'.out = o.out ∧ o'.done = o.done ∧ ops = []) ∨
        Answered ip cs side en p₀ o.slot log ops IsSend) ∧
      ∀ sl ws d, SendInv asRef o sl ws d → ∃ d', SendInv asRef o' (sl ++ sent ops) ws (d || d') ∧
        (d' = true → Refused ip cs side en p₀ o.slot log ops ∧ going = false ∧
          (d = false → List.IsPrefix (sl ++ sent ops) ws.flatten)) := by
  unfold over.Over.write_some at h
  cases hout : o.out with
  | none =>
    rw [hout] at h
    obtain ⟨⟨oo, left⟩, hm, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
    refine ⟨rfl, rfl, [], by simpa using hr, by simp, fun rest hrest hne => ?_,
      fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
    · unfold Held at hrest
      rw [hout] at hrest
      exact absurd hrest hne
    · simpa using SendInv.of_out_none (o' := ({ o with out := none } : over.Over S B)) hout rfl hinv
  | some sp =>
    rw [hout] at h
    obtain ⟨⟨oo, left⟩, hm, h⟩ := bind_ok_inv h
    dsimp only at hm
    obtain ⟨s, hs, hm⟩ := bind_ok_inv hm
    obtain ⟨l₁, hl₁, hm⟩ := bind_ok_inv hm
    have hl₁ := lift_ok hl₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
    have hlv : l₁.val = s.val.length - o.done.val := by
      rw [hl₁, sat_sub_val]
      simp
    -- The held write is `s`.
    have before : ∀ sl ws d, SendInv asRef o sl ws d → o.control = none ∧ ∃ ws₀ s₀,
        ws = ws₀ ++ [s.val] ∧ Sends ws₀ s₀ ∧ o.done.val ≤ s.val.length ∧
        sl = s₀ ++ s.val.take o.done.val ∧ (d = false → s₀ = ws₀.flatten) := by
      intro sl ws d hinv
      unfold SendInv at hinv
      rw [hout] at hinv
      obtain ⟨hctl, ws₀, s₀, w, hw, hws, hs₀, hd, hsl, h₀⟩ := hinv
      have hw' : w = s.val := hw.unique ⟨s, hs, rfl⟩
      subst hw'
      exact ⟨hctl, ws₀, s₀, hws, hs₀, hd, hsl, h₀⟩
    have rest_of : ∀ rest, Held asRef o rest → rest = s.val.drop o.done.val := by
      intro rest hrest
      unfold Held at hrest
      rw [hout] at hrest
      obtain ⟨w, hw, rfl⟩ := hrest
      rw [hw.unique ⟨s, hs, rfl⟩]
    simp only [uncurry_apply_pair] at h
    split at h
    · -- Nothing left to send: the write is done.
      rename_i hz
      have hz : l₁.val = 0 := by simp [hz]
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, rfl, [], by simpa using hr, by simp, fun rest hrest hne => ?_,
        fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
      · rw [rest_of rest hrest] at hne
        exact absurd (List.drop_eq_nil_of_le (by omega)) hne
      · obtain ⟨-, ws₀, s₀, rfl, hs₀, -, hsl, h₀⟩ := before sl ws d hinv
        have hwhole : s.val.take o.done.val = s.val := List.take_of_length_le (by omega)
        unfold SendInv
        simp only [sent_nil, List.append_nil, Bool.or_false]
        rw [hsl, hwhole]
        exact ⟨Sends.snoc hs₀ (List.prefix_refl _), fun hd₀ => by rw [h₀ hd₀]; simp⟩
    · rename_i hz
      have hz : l₁.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by simpa using h0))
      obtain ⟨⟨p₁, count⟩, hm2, h⟩ := bind_ok_inv h
      obtain ⟨⟨o₁, back⟩, hwf, hm2⟩ := bind_ok_inv hm2
      -- The write stays held and nothing is SENT.
      have kept : ∀ {p₂ : P}, Reached ip cs side (Ends en) p₀ p₂ log →
          ({ o with out := some sp } : over.Over S B).slot = o.slot ∧
          ({ o with out := some sp } : over.Over S B).control = o.control ∧ ∃ ops,
          Reached ip cs side (Ends en) p₀ p₂ (log ++ tagged (side o.slot) ops) ∧
          (∀ op ∈ ops, ∃ t, op = .send t) ∧
          (∀ rest, Held asRef o rest → rest ≠ [] →
            (false = false ∧ ({ o with out := some sp } : over.Over S B).out = some sp ∧
              ({ o with out := some sp } : over.Over S B).done = o.done ∧ ops = []) ∨
            Answered ip cs side en p₀ o.slot log ops IsSend) ∧
          ∀ sl ws d, SendInv asRef o sl ws d → ∃ d',
            SendInv asRef ({ o with out := some sp } : over.Over S B) (sl ++ sent ops) ws (d || d') ∧
            (d' = true → Refused ip cs side en p₀ o.slot log ops ∧ false = false ∧
              (d = false → List.IsPrefix (sl ++ sent ops) ws.flatten)) := by
        intro p₂ hr₂
        refine ⟨rfl, rfl, [], by simpa using hr₂, by simp,
          fun _ _ _ => .inl ⟨rfl, rfl, rfl, rfl⟩, fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
        simpa using SendInv.congr (o' := ({ o with out := some sp } : over.Over S B)) hout.symm rfl rfl
          hinv
      cases o₁ with
      | none =>
        simp only [uncurry_apply_pair] at hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm2)
        obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
        exact kept (Reached.write hr hwf (by simp) (fun _ => rfl))
      | some room =>
        simp only [uncurry_apply_pair] at hm2
        obtain ⟨bs, hbs, hm2⟩ := bind_ok_inv hm2
        obtain ⟨⟨c₁, room₁⟩, hcp, hm2⟩ := bind_ok_inv hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm2)
        have hbs' : s = bs := bytes_det hs hbs
        subst hbs'
        obtain ⟨hlen, hle, hdone, htake⟩ := copy_part_ok hcp
        simp only [uncurry_apply_pair] at h
        have hwr : Reached ip cs side (Ends en) p₀ (back (some room₁)) log :=
          Reached.write hr hwf (by intro r hr'; cases hr'; exact ⟨room₁, rfl, hlen⟩) (by simp)
        split at h
        · obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
          exact kept hwr
        · rename_i hc
          have hc : c₁.val ≠ 0 := by
            intro h0; apply hc; exact UScalar.eq_of_val_eq (by simpa using h0)
          obtain ⟨i, hi, h⟩ := bind_ok_inv h
          have hi := lift_ok hi
          obtain ⟨⟨answer, p₂⟩, hcall, h⟩ := bind_ok_inv h
          have hn : i.val = c₁.val := by rw [hi]; exact cast_u64 c₁
          have hd := hdone hc
          simp only [Slice.length] at hd
          -- The SEND, answered other than `Waits`.
          have answered : ∀ {c : Called (Call Unit) C} {p₃ : P},
              cs.call (back (some room₁)) now o.slot (Call.Send i ()) = ok (c, p₃) →
              (∀ w, c ≠ .Waits w) → ∀ ops, Answered ip cs side en p₀ o.slot log ops IsSend :=
            fun hc₃ hne ops => ⟨back (some room₁), [], now, _, _, _, List.nil_prefix,
              by simpa using hwr, ⟨i, rfl⟩, hc₃, hne⟩
          -- A SEND refused, or on a slot that names no stream, drops the write.
          have dropped : ∀ {c : Called (Call Unit) C},
              cs.call (back (some room₁)) now o.slot (Call.Send i ()) = ok (c, p₂) →
              ((∃ e, c = .Refused e) ∨ (∃ e, c = .Gone e)) →
              ({ o with out := none } : over.Over S B).slot = o.slot ∧
              ({ o with out := none } : over.Over S B).control = o.control ∧ ∃ ops,
              Reached ip cs side (Ends en) p₀ p₂ (log ++ tagged (side o.slot) ops) ∧
              (∀ op ∈ ops, ∃ t, op = .send t) ∧
              (∀ rest, Held asRef o rest → rest ≠ [] →
                (false = false ∧ ({ o with out := none } : over.Over S B).out = some sp ∧
                  ({ o with out := none } : over.Over S B).done = o.done ∧ ops = []) ∨
                Answered ip cs side en p₀ o.slot log ops IsSend) ∧
              ∀ sl ws d, SendInv asRef o sl ws d → ∃ d',
                SendInv asRef ({ o with out := none } : over.Over S B) (sl ++ sent ops) ws (d || d') ∧
                (d' = true → Refused ip cs side en p₀ o.slot log ops ∧ false = false ∧
                  (d = false → List.IsPrefix (sl ++ sent ops) ws.flatten)) := by
            intro c hc₂ hrg
            have hne : c ≠ .Taken := by rcases hrg with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp
            have hnw : ∀ w, c ≠ .Waits w := by
              intro w; rcases hrg with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp
            refine ⟨rfl, rfl, [], by simpa using Reached.untaken hwr hc₂ hne, by simp,
              fun _ _ _ => .inr (answered hc₂ hnw _), fun sl ws d hinv => ⟨true, ?_, fun _ => ?_⟩⟩
            · obtain ⟨-, ws₀, s₀, rfl, hs₀, -, hsl, -⟩ := before sl ws d hinv
              unfold SendInv
              simp only [List.append_nil, sent_nil, Bool.or_true]
              rw [hsl]
              exact ⟨Sends.snoc hs₀ (List.take_prefix _ _), fun h => absurd h (by simp)⟩
            · refine ⟨⟨p, back (some room₁), [], now, i, (), c, p₂, room, room₁, back, List.nil_prefix,
                by simpa using hr, hwf, hlen, by rw [hn, hlen]; exact hle, rfl, hc₂, hrg⟩, rfl,
                fun hd₀ => ?_⟩
              -- What was SENT before the drop: every earlier write, then a prefix of this one.
              obtain ⟨-, ws₀, s₀, rfl, -, -, hsl, h₀⟩ := before sl ws d hinv
              rw [sent_nil, List.append_nil, hsl, h₀ hd₀]
              simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
              exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
          cases answer with
          | Taken =>
            simp only [uncurry_apply_pair] at h
            obtain ⟨i₁, hi₁, h⟩ := bind_ok_inv h
            have hi₁ := add_ok hi₁
            have hreach := Reached.send (n := i) (x := ()) hr hwf hlen (by rw [hn, hlen]; exact hle)
              rfl hcall
            have hsent : room₁.val.take i.val = (s.val.drop o.done.val).take c₁.val := by
              rw [hn, htake]
            have key : ∀ sl s₀ : List U8, sl = s₀ ++ s.val.take o.done.val →
                sl ++ sent [.send (room₁.val.take i.val)] = s₀ ++ s.val.take i₁.val := by
              intro sl s₀ hsl
              rw [hsl, sent_send, hsent, hi₁, List.take_add, List.append_assoc]
            have hans := answered hcall (by simp)
            split at h
            · -- The rest of the write SENT: it is done.
              rename_i hge
              simp only [ge_iff_le, UScalar.le_equiv] at hge
              obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
              refine ⟨rfl, rfl, [.send (room₁.val.take i.val)], by simpa [tagged] using hreach,
                by simp, fun _ _ _ => .inr (hans _), fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
              obtain ⟨-, ws₀, s₀, rfl, hs₀, -, hsl, h₀⟩ := before sl ws d hinv
              have hwhole : s.val.take i₁.val = s.val := List.take_of_length_le (by omega)
              unfold SendInv
              simp only [Bool.or_false]
              rw [key sl s₀ hsl, hwhole]
              refine ⟨Sends.snoc hs₀ (List.prefix_refl _), fun hd₀ => ?_⟩
              rw [h₀ hd₀]
              simp
            · -- Part of the write SENT: the rest stays held.
              rename_i hge
              simp only [ge_iff_le, UScalar.le_equiv, not_le] at hge
              obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
              refine ⟨rfl, rfl, [.send (room₁.val.take i.val)], by simpa [tagged] using hreach,
                by simp, fun _ _ _ => .inr (hans _), fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
              obtain ⟨hctl, ws₀, s₀, rfl, hs₀, -, hsl, h₀⟩ := before sl ws d hinv
              unfold SendInv
              simp only [Bool.or_false]
              exact ⟨hctl, ws₀, s₀, s.val, ⟨s, hs, rfl⟩, rfl, hs₀, by omega, key sl s₀ hsl, h₀⟩
          | Waits t =>
            obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
            exact kept (Reached.untaken hwr hcall (by simp))
          | Gone e =>
            obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
            exact dropped hcall (.inr ⟨e, rfl⟩)
          | Refused e =>
            obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
            exact dropped hcall (.inl ⟨e, rfl⟩)

/-- A held write is read (`Octets::bytes`) by every step of it that returns. -/
theorem write_some_reads {o o' : over.Over S B} {p p' : P} {now : fictionet_core.Time}
    {going : Bool} (h : over.Over.write_some asRef cl ip cs o p now = ok (going, o', p'))
    {sp : fictionet_core.byte_stream.octets.Octets B} (hout : o.out = some sp) :
    ∃ w, Reads asRef sp w := by
  unfold over.Over.write_some at h
  rw [hout] at h
  obtain ⟨⟨oo, left⟩, hm, -⟩ := bind_ok_inv h
  dsimp only at hm
  obtain ⟨s, hs, -⟩ := bind_ok_inv hm
  exact ⟨s.val, s, hs, rfl⟩

/-- The held control called: CLOSE for a finish or a close, ABORT for an
abort, logged when the provider took it. Taken, refused, or on a slot that
names no stream, it is no longer held; answered `Waits`, it stays held and
the loop stops. -/
theorem carry_control_ok {side : S → Side} {p₀ : P} {o o' : over.Over S B} {p p' : P}
    {now : fictionet_core.Time} {going : Bool} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.carry_control asRef cl ip cs o p now = ok (going, o', p')) :
    o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ ∃ ops,
      Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) ops) ∧
      (∀ op ∈ ops, op = .close ∨ op = .abort) ∧
      List.Sublist (ops ++ heldOp o'.control) (heldOp o.control) ∧
      ∀ c, o.control = some c → (going = false ∧ o'.control = o.control ∧ ops = []) ∨
        Answered ip cs side en p₀ o.slot log ops (· = controlCall c) := by
  unfold over.Over.carry_control at h
  cases hc : o.control with
  | none =>
    rw [hc] at h
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
    exact ⟨rfl, rfl, rfl, [], by simpa using hr, by simp, by simp [hc], fun c hc' => by simp at hc'⟩
  | some c =>
    rw [hc] at h
    obtain ⟨call, hcall₀, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, p₁⟩, hcall, h⟩ := bind_ok_inv h
    have hcc : call = controlCall c := by
      cases c <;> exact (Result.ok_injective hcall₀).symm
    subst hcc
    have ans : (∀ w, r ≠ .Waits w) → ∀ ops c', some c = some c' →
        Answered ip cs side en p₀ o.slot log ops (· = controlCall c') := by
      intro hne ops c' hc'
      cases hc'
      exact ⟨p, [], now, controlCall c, r, p₁, List.nil_prefix, by simpa using hr, rfl, hcall, hne⟩
    cases r with
    | Taken =>
      cases c <;> obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      · exact ⟨rfl, rfl, rfl, [.close], by simpa [tagged] using Reached.close hr hcall, by simp,
          List.Sublist.refl _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
      · exact ⟨rfl, rfl, rfl, [.close], by simpa [tagged] using Reached.close hr hcall, by simp,
          List.Sublist.refl _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
      · exact ⟨rfl, rfl, rfl, [.abort], by simpa [tagged] using Reached.abort hr hcall, by simp,
          List.Sublist.refl _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
    | Waits w =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, rfl, rfl, [], by simpa using Reached.untaken hr hcall (by simp), by simp, ?_,
        fun _ _ => .inl ⟨rfl, hc, rfl⟩⟩
      rw [hc]
      exact List.Sublist.refl _
    | Gone e =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      exact ⟨rfl, rfl, rfl, [], by simpa using Reached.untaken hr hcall (by simp), by simp,
        List.nil_sublist _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
    | Refused e =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      exact ⟨rfl, rfl, rfl, [], by simpa using Reached.untaken hr hcall (by simp), by simp,
        List.nil_sublist _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩


end Send

end Streams.Over
