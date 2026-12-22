import Ipv6Walk
import Ipv6DecodeStep
import Ipv6Walk.Constants

/-! # The field `ipv6::decode` returns, for a walk that ends at a fragment

`ipv6::decode` returns the Next Header field that names the walk's last
header: the field the walk's last step read. `Ipv6Walk.walk_spec` relates the
walk to `rfc/ip`'s `walkChain`; this file tracks the extension headers the
walk records (`Ipv6DecodeStep.StepX`) and the field along with them. A walk
that ends at a fragment's data records the Fragment header at its end; the
headers before it are the ones the walk went on from, and the field is the
position of the last of them, or 6 (the fixed header's Next Header) when there
are none. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6Walk Ipv6DecodeStep

set_option autoImplicit false

namespace Ipv6DecodeField

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

/-- The walk's recorded headers `exts` name the fragment at `a` as the last
header, with the field `fld` naming the header before it. -/
def FieldOK (exts : List Ipv6ExtEntry) (a fld : Nat) : Prop :=
  (∃ e ∈ exts, e.pos = a) ∧ (∀ e ∈ exts, e.pos ≤ a) ∧
    fld = (match (exts.filter (fun h => h.pos < a)).getLast? with
      | some h => h.pos
      | none => 6)

theorem fieldOK_end (pre cwx : List Ipv6ExtEntry) (a0 pos fld : Nat)
    (hpre : ∀ e ∈ pre, e.pos < pos)
    (hfld : fld = (match pre.getLast? with | some h => h.pos | none => 6))
    (ha : a0 = pos) (ho : OnlyAt pos cwx) : FieldOK (pre ++ cwx) a0 fld := by
  obtain ⟨e, rfl, he⟩ := (onlyAt_iff pos cwx).mp ho
  subst ha
  unfold FieldOK
  refine ⟨⟨e, by simp, he⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_of_lt (hpre x h)
    · simp at h; subst h; exact le_of_eq he
  · have h1 : pre.filter (fun h => h.pos < a0) = pre :=
      List.filter_eq_self.mpr (fun x hx => by simpa using hpre x hx)
    have h2 : [e].filter (fun h => h.pos < a0) = [] := by simp [he]
    rw [List.filter_append, h1, h2, List.append_nil]
    exact hfld

include hrep in
/-- The loop: from a Rust step, the walk's recorded headers after the
headers `pre` are what the spec walk from the step records; the field the loop
returns is the one the last step read. -/
theorem loop_x (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool) (pre : List Ipv6ExtEntry),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val →
      StepX cfg p bd (WC cfg p bd nx.val f.val fst a.val) a.val going →
      (∀ e ∈ pre, e.pos < a.val) →
      f.val = (match pre.getLast? with | some h => h.pos | none => 6) →
      ipv6.walk_loop inst going p bd nx a f fst ⦃ r => match r.2 with
        | .End (.Fragment a0) => FieldOK (pre ++ (WC cfg p bd nx.val f.val fst a.val).exts) a0.val r.1.val
        | _ => True ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst pre hn h40 hle hx hpre hfld
    cases going with
    | Next n' a' f' =>
      simp only [StepX] at hx
      omega
    | End t =>
      rw [ipv6.walk_loop]
      cases t with
      | Fragment a0 =>
        simp only [StepX] at hx
        simp only [WP.spec_ok]
        exact fieldOK_end pre _ a0.val a.val f.val hpre hfld hx.1 hx.2
      | _ => simp only [WP.spec_ok]
    | Refused e =>
      rw [ipv6.walk_loop]
      simp only [WP.spec_ok]
  | succ n ih =>
    intro going nx a f fst pre hn h40 hle hx hpre hfld
    cases going with
    | Next n' a' f' =>
      simp only [StepX] at hx
      obtain ⟨hlt, hle', hf', hcons⟩ := hx
      obtain ⟨e0, hcw0, he0⟩ := (consAt_iff _ _ _).mp hcons
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_x hrep p bd n' a' f' false hE (by omega) hle' hend)
      intro g hg
      have hpre' : ∀ e ∈ pre ++ [e0], e.pos < a'.val := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact lt_trans (hpre e h) (by omega)
        · simp at h; subst h; omega
      have hfl : (pre ++ [e0]).getLast? = some e0 := by simp
      have hfld' : f'.val = (match (pre ++ [e0]).getLast? with | some h => h.pos | none => 6) := by
        rw [hfl]; simp only; rw [hf', he0]
      have := ih g n' a' f' false (pre ++ [e0]) (by omega) (by omega) hle' hg hpre' hfld'
      have hEq : pre ++ (WC cfg p bd nx.val f.val fst a.val).exts =
          (pre ++ [e0]) ++ (WC cfg p bd n'.val f'.val false a'.val).exts := by
        rw [hcw0]; simp
      apply WP.spec_mono this
      intro r hr
      rcases r with ⟨fld, s⟩
      cases s with
      | End t =>
        cases t with
        | Fragment a0 =>
          rw [hEq]; exact hr
        | _ => exact trivial
      | Next _ _ _ => exact trivial
      | Refused _ => exact trivial
    | End t =>
      rw [ipv6.walk_loop]
      cases t with
      | Fragment a0 =>
        simp only [StepX] at hx
        simp only [WP.spec_ok]
        exact fieldOK_end pre _ a0.val a.val f.val hpre hfld hx.1 hx.2
      | _ => simp only [WP.spec_ok]
    | Refused e =>
      rw [ipv6.walk_loop]
      simp only [WP.spec_ok]

include hrep in
/-- The walk over the headers after the fixed header: the field it returns
names the fragment's last header of the walk `WC` records. -/
theorem walk_x (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (h40 : 40 ≤ bd.end.val) (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.walk inst p bd ⦃ r => match r with
      | .Ok (t, fld) => ∀ a0, t = .Fragment a0 →
          FieldOK (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40).exts a0.val fld.val
      | .Err _ => True ⦄ := by
  unfold ipv6.walk
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nx, hnx⟩
  rw [ProtoIp.ipv6_HEADER_eq]
  apply WP.spec_bind (step_x hrep p bd nx 40#usize 6#usize true hE (by simp) (by simpa using h40) hend)
  intro g hg
  have hl := loop_x hrep p bd hE hend (bd.end.val - (40#usize : Usize).val) g nx 40#usize 6#usize true []
    (by simp) (by simp) (by simpa using h40) hg (by simp)
    (by simp [show (6#usize : Usize).val = 6 from rfl])
  apply WP.spec_bind hl
  intro r hr
  obtain ⟨fld, s⟩ := r
  cases s with
  | Next _ _ _ => exact (WP.spec_ok _).mpr trivial
  | End t =>
    cases t with
    | Fragment a0 =>
      have e6 : nx.val = byteAt (wire p.val) 6 := hnx
      rw [e6] at hr
      refine (WP.spec_ok _).mpr ?_
      intro a0' ha
      cases ha
      exact hr
    | _ =>
      refine (WP.spec_ok _).mpr ?_
      intro a0' ha
      cases ha
  | Refused e => exact (WP.spec_ok _).mpr trivial

include hrep hup in
/-- The tail of `ipv6.decode` after early Hop-by-Hop option checking passed,
with the field the walk returns for a fragment's data. -/
theorem decode_tail_x (p : Slice U8) (base : Usize) (nh : U8)
    (h40' : 40 ≤ p.length) (v6 : v6Version (wire p.val) = 6)
    (bv : base.val = v6PayloadLength (wire p.val))
    (nv : nh.val = v6NextHeader (wire p.val))
    (hearly : v6EarlyHbhError cfg (wire p.val) = none) :
    ((do
      let payload ← ipv6.payload_length p base
      let i13 := Slice.len p
      let i14 ← i13 - ipv6.HEADER
      if i14 < payload
      then ok (core.result.Result.Err ipv6.Error.Truncated)
      else
        if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
        then let e ← ipv6.missing_jumbo inst p
             ok (core.result.Result.Err e)
        else
          let i15 ← ipv6.HEADER + payload
          let r1 ← ipv6.walk inst p { «end» := i15, payload, base }
          match r1 with
          | core.result.Result.Ok p1 =>
            let (tail, field) := p1
            let i16 ← ipv6.be128 p 8#usize
            let i17 ← ipv6.be128 p 24#usize
            ok (core.result.Result.Ok
              ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
          | core.result.Result.Err error => ok (core.result.Result.Err error)) :
      Result (core.result.Result ipv6.Packet ipv6.Error))
    ⦃ r => match r with
      | .Ok k => (ipv6Walk cfg (wire p.val)).result = .ok (tailSpec k.tail) ∧
          40 ≤ (wire p.val).length ∧ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
          v6Version (wire p.val) = 6 ∧ k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          v6EarlyHbhError cfg (wire p.val) = none ∧
          (∀ a0, k.tail = .Fragment a0 → FieldOK (ipv6Walk cfg (wire p.val)).exts a0.val k.field.val)
      | .Err e => Ipv6HasError cfg (wire p.val) (spec6 e) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  rw [ProtoIp.ipv6_HEADER_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_PAYLOAD_MAX_eq]
  step with payload_length_spec p base h40' bv as ⟨payload, hpay⟩
  step as ⟨i14, hi14⟩
  split
  · rename_i ht
    have : (wire p.val).length < 40 + v6PacketPayloadLength (wire p.val) := by
      rw [hb, ← hpay]; scalar_tac
    simp only [WP.spec_ok, spec6, Ipv6HasError]
    exact Or.inr ⟨v6, hearly, this⟩
  rename_i ht
  have hfit : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := by
    rw [hb, ← hpay]; scalar_tac
  split
  · rename_i hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨hb0, h6⟩, hp⟩ := hj
    have pl0 : v6PayloadLength (wire p.val) = 0 := by rw [← bv, hb0]; rfl
    have nh0 : v6NextHeader (wire p.val) = 0 := by rw [← nv, h6]; rfl
    have hvj : v6ValidJumboField (wire p.val) = none := by
      rw [valid_none_iff _ pl0, ← hpay]; scalar_tac
    apply WP.spec_bind (missing_jumbo_spec hrep p h40' pl0 nh0 hvj)
    intro e he
    simp only [WP.spec_ok]
    exact hasError_of_refuses _ _ (by rw [hb]; exact h40') hfit v6 he
  rename_i hj
  have hnot : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro ⟨a, c, d⟩
    apply hj
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨UScalar.eq_of_val_eq (by rw [bv, a]; rfl), UScalar.eq_of_val_eq (by rw [nv, c]; rfl)⟩, ?_⟩
    have := (valid_none_iff _ a).mp d
    rw [← hpay] at this; scalar_tac
  step as ⟨i7, hi7⟩
  have weq : WC cfg p { «end» := i7, payload := payload, base := base } (byteAt (wire p.val) 6) 6 true 40 =
      ipv6Walk cfg (wire p.val) := by
    rw [walk_eq _ hnot]
    unfold WC v6Payload
    simp only [hpay, hi7, bv, slice_seg]
    congr
  apply WP.spec_bind (spec_and (walk_spec hrep hup p { «end» := i7, payload := payload, base := base }
    (by rw [hi7]; scalar_tac) (by rw [hi7]; omega) (by rw [hi7]))
    (walk_x hrep p { «end» := i7, payload := payload, base := base }
    (by rw [hi7]; scalar_tac) (by rw [hi7]; omega) (by rw [hi7])))
  intro r hr
  obtain ⟨hr1, hr2⟩ := hr
  rw [weq] at hr1 hr2
  cases r with
  | Ok tf =>
    obtain ⟨t, fld⟩ := tf
    simp only at hr1 hr2
    step with be128_spec p 8#usize (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega) as ⟨s8, hs8⟩
    step with be128_spec p 24#usize (by simp only [show (24#usize : Usize).val = 24 from rfl]; omega) as ⟨d24, hd24⟩
    exact ⟨hr1, by omega, hfit, v6, by rw [hi7, hpay], hs8, hd24, hearly, fun a0 ha => hr2 a0 ha⟩
  | Err e =>
    simp only at hr1
    simp only [WP.spec_ok]
    exact hasError_of_refuses _ _ (by rw [hb]; exact h40') hfit v6 hr1

include hrep hup in
/-- **The field `ipv6::decode` returns.** -/
theorem decode_x (p : Slice U8) :
    ipv6.decode inst p ⦃ r => match r with
      | .Ok k => (ipv6Walk cfg (wire p.val)).result = .ok (tailSpec k.tail) ∧
          40 ≤ (wire p.val).length ∧ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
          v6Version (wire p.val) = 6 ∧ k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          v6EarlyHbhError cfg (wire p.val) = none ∧
          (∀ a0, k.tail = .Fragment a0 → FieldOK (ipv6Walk cfg (wire p.val)).exts a0.val k.field.val)
      | .Err e => Ipv6HasError cfg (wire p.val) (spec6 e) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.decode
  simp only []
  split
  · rename_i h
    rw [ProtoIp.ipv6_HEADER_eq] at h
    have : (wire p.val).length < 40 := by rw [hb]; scalar_tac
    simp only [WP.spec_ok, spec6, Ipv6HasError]; exact Or.inl this
  rename_i h40
  rw [ProtoIp.ipv6_HEADER_eq] at h40
  have h40' : 40 ≤ p.length := by scalar_tac
  step with idx_spec p 0#usize (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega) as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  have vv : i2.val = v6Version (wire p.val) := by
    rw [hi2, Nat.shiftRight_eq_div_pow, hi1]; rfl
  split
  · rename_i hv
    have : v6Version (wire p.val) ≠ 6 := by rw [← vv]; simpa using hv
    simp only [WP.spec_ok, spec6, Ipv6HasError]
    exact ⟨by rw [hb]; omega, this⟩
  rename_i hv
  have v6 : v6Version (wire p.val) = 6 := by rw [← vv]; simpa using hv
  step with be16_spec p 4#usize (by scalar_tac) as ⟨i3, hi3⟩
  step as ⟨base, hbase⟩
  have bv : base.val = v6PayloadLength (wire p.val) := by
    rw [hbase, U16.cast_Usize_val_eq, hi3]; rfl
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨i4, hi4⟩
  have nv : i4.val = v6NextHeader (wire p.val) := hi4
  have h48 : ipv6.HEADER + 8#usize = ok 48#usize := by
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 8#usize) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
    have : v = 48#usize := UScalar.eq_of_val_eq (by rw [hvv, ProtoIp.ipv6_HEADER_eq]; rfl)
    rw [hv, this]
  rw [h48]; simp only [bind_ok]
  split
  · rename_i hcand
    simp only [Bool.and_eq_true, decide_eq_true_eq, ProtoIp.ipv6_HOP_BY_HOP_eq] at hcand
    obtain ⟨⟨hb0, hnh0⟩, hge48⟩ := hcand
    have pl0 : v6PayloadLength (wire p.val) = 0 := by rw [← bv, hb0]; rfl
    have nh0 : v6NextHeader (wire p.val) = nhHopByHop := by rw [← nv, hnh0]; rfl
    have h41 : ipv6.HEADER + 1#usize = ok 41#usize := by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 1#usize) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
      have : v = 41#usize := UScalar.eq_of_val_eq (by rw [hvv, ProtoIp.ipv6_HEADER_eq]; rfl)
      rw [hv, this]
    rw [h41]; simp only [bind_ok]
    step with idx_spec p 41#usize (by scalar_tac) as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨hbh_end, hhbh⟩
    have hev : hbh_end.val = 48 + 8 * byteAt (wire p.val) 41 := by
      rw [hhbh, hi10, hi9, U8.cast_Usize_val_eq, hi8]
    split
    · rename_i hge
      have hfitH : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
        rw [hb, ← hev]; scalar_tac
      have h42 : ipv6.HEADER + 2#usize = ok 42#usize := by
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 2#usize) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
        have : v = 42#usize := UScalar.eq_of_val_eq (by rw [hvv, ProtoIp.ipv6_HEADER_eq]; rfl)
        rw [hv, this]
      rw [h42]; simp only [bind_ok]
      unfold ipv6.options
      simp only [bind_ok]
      have hopt := options_loop_spec hrep p hbh_end 0#usize true 40 (by scalar_tac)
        (hbh_end.val - 42) 42#usize (by simp) (by show 42 ≤ hbh_end.val; omega)
      apply WP.spec_bind hopt
      intro r hr
      have hseg : seg (wire p.val) 42 hbh_end.val = slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) := by
        rw [slice_seg, show 42 + (6 + 8 * byteAt (wire p.val) 41) = hbh_end.val by omega]
      have hearly_eq : v6EarlyHbhError cfg (wire p.val) =
          (walkOptions cfg true 40 0 42 (seg (wire p.val) 42 hbh_end.val)).stop := by
        unfold v6EarlyHbhError
        simp only [pl0, nh0, hfitH, and_self, ↓reduceIte, hseg]
      cases r with
      | Ok _ =>
        simp only [OptRel] at hr
        rw [show (0#usize : Usize).val = 0 from rfl, show (42#usize : Usize).val = 42 from rfl] at hr
        rw [hr] at hearly_eq
        exact decode_tail_x hrep hup p base i4 h40' v6 bv nv hearly_eq
      | Err e =>
        simp only [OptRel] at hr
        rw [show (0#usize : Usize).val = 0 from rfl, show (42#usize : Usize).val = 42 from rfl] at hr
        rw [hr] at hearly_eq
        have hn := wo_ne (cfg := cfg) true 40 0 (hbh_end.val - 42) 42 (seg (wire p.val) 42 hbh_end.val)
          (by rw [seg_length _ _ _ (by omega)])
        rw [hr] at hn
        simp only [WP.spec_ok]
        exact hasError_of_early _ _ (by rw [hb]; exact h40') v6 hearly_eq
          (fun h => hn.1 (by rw [h])) (fun h => hn.2 (by rw [h]))
    · rename_i hlt
      have hshort : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
        rw [hb, ← hev]; scalar_tac
      have hearly : v6EarlyHbhError cfg (wire p.val) = none := by
        unfold v6EarlyHbhError
        exact ite_eq_right_of_eq_false _ _ (eq_false fun hc => hshort hc.2.2)
      exact decode_tail_x hrep hup p base i4 h40' v6 bv nv hearly
  · rename_i hnocand
    have hearly : v6EarlyHbhError cfg (wire p.val) = none := by
      unfold v6EarlyHbhError
      split
      · rename_i hc
        exfalso
        apply hnocand
        simp only [Bool.and_eq_true, decide_eq_true_eq, ProtoIp.ipv6_HOP_BY_HOP_eq]
        refine ⟨⟨UScalar.eq_of_val_eq (by rw [bv, hc.1]; rfl),
          UScalar.eq_of_val_eq (by rw [nv, hc.2.1]; rfl)⟩, ?_⟩
        have : 48 ≤ p.length := by rw [← hb]; omega
        scalar_tac
      · rfl
    exact decode_tail_x hrep hup p base i4 h40' v6 bv nv hearly

include hrep hup in
/-- **The field `ipv6::decode` returns for a walk that ends at a fragment's
data.** The Next Header field that names the walk's last header, the
fragment's Fragment header is the last one: the field is the position of the
header before it, or 6 (the fixed header's Next Header) when it is the first
header after the fixed header. -/
theorem decode_field_spec (p : Slice U8) :
    ipv6.decode inst p ⦃ r => ∀ k a, r = .Ok k → k.tail = .Fragment a →
      (∃ e ∈ (ipv6Walk cfg (wire p.val)).exts, e.pos = a.val) ∧
      (∀ e ∈ (ipv6Walk cfg (wire p.val)).exts, e.pos ≤ a.val) ∧
      k.field.val = (match ((ipv6Walk cfg (wire p.val)).exts.filter (fun h => h.pos < a.val)).getLast? with
        | some h => h.pos
        | none => 6) ⦄ := by
  apply WP.spec_mono (decode_x hrep hup p)
  intro r hr k a hk ht
  subst hk
  obtain ⟨-, -, -, -, -, -, -, -, hf⟩ := hr
  exact hf a ht

end Ipv6DecodeField
