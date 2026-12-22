import FictionetProtoIp
import Ip.Facts.ProtoSpec
import Ipv6Walk
import Ipv6Walk.Constants

/-! # The exts of one step of the IPv6 walk

`Ipv6Walk.step_spec` relates one Rust step to `rfc/ip`'s `walkChain` through
`StepRel`, which says nothing about the extension headers the spec records.
This file gives the same step lemmas with the recorded headers instead: a
Next step from the header at `pos` records the entry for `pos` and then what
the walk from the next header records; the Fragment end at `pos` records just
its entry. The proofs follow `Ipv6Walk`'s. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6Walk

set_option autoImplicit false

namespace Ipv6DecodeStep

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

/-- `xs` is the entry at `pos` followed by `rest`. -/
def ConsAt (pos : Nat) (rest : List Ipv6ExtEntry) : List Ipv6ExtEntry → Prop
  | e :: xs => e.pos = pos ∧ xs = rest
  | [] => False

/-- `xs` is one entry, at `pos`. -/
def OnlyAt (pos : Nat) : List Ipv6ExtEntry → Prop
  | [e] => e.pos = pos
  | _ => False

theorem consAt_iff (pos : Nat) (rest xs : List Ipv6ExtEntry) :
    ConsAt pos rest xs ↔ ∃ e, xs = e :: rest ∧ e.pos = pos := by
  cases xs with
  | nil => simp [ConsAt]
  | cons e ys => simp [ConsAt, and_comm]

theorem onlyAt_iff (pos : Nat) (xs : List Ipv6ExtEntry) :
    OnlyAt pos xs ↔ ∃ e, xs = [e] ∧ e.pos = pos := by
  match xs with
  | [] => simp [OnlyAt]
  | [e] => simp [OnlyAt]
  | _ :: _ :: _ => simp [OnlyAt]

/-- What one Rust step records against the spec walk `cw` from `pos`: a
Next step goes on from `pos` to a header after it, named by `pos`, and the
walk there records what `cw` records after `pos`'s entry; the Fragment end
records only `pos`'s entry. A refused step says nothing. -/
def StepX (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (cw : ChainWalk) (pos : Nat) : ipv6.Step → Prop
  | .Next n a f => pos < a.val ∧ a.val ≤ bd.end.val ∧ f.val = pos ∧
      ConsAt pos (WC cfg p bd n.val f.val false a.val).exts cw.exts
  | .End (.Fragment a) => a.val = pos ∧ OnlyAt pos cw.exts
  | _ => True

/-- Both specs of one computation hold of its value. -/
theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨v, hv, hP⟩ := ok_of_spec h1
  obtain ⟨w, hw, hQ⟩ := ok_of_spec h2
  rw [hv, Result.ok.injEq] at hw
  subst hw
  rw [hv, WP.spec_ok]
  exact ⟨hP, hQ⟩

include hrep in
/-- A Hop-by-Hop Options, Destination Options or Routing header. -/
theorem ext_x (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val)
    (hx : next.val = 0 ∨ next.val = 60 ∨ next.val = 43) (hf : next.val = 0 → first = true) :
    ipv6.extension inst p bd next at' field ⦃ s =>
      StepX cfg p bd (WC cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  have n59 : ¬ next.val = nhNoNext := by unfold nhNoNext; omega
  have hmis : ¬ (next.val = nhHopByHop ∧ ¬ first = true) := by
    unfold nhHopByHop; intro ⟨h0, h1⟩; exact h1 (hf h0)
  have hx' : next.val = nhHopByHop ∨ next.val = nhDestination ∨ next.val = nhRouting := by
    unfold nhHopByHop nhDestination nhRouting; omega
  generalize hcw : WC cfg p bd next.val field.val first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp only [n59, ↓reduceIte, hmis, hx'] at hcw
  unfold ipv6.extension
  step as ⟨i, hi⟩
  split
  · rename_i hshort
    have : (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
    simp only [this, ↓reduceIte] at hcw
    simp only [WP.spec_ok, StepX]
  rename_i hlong
  have hl2 : ¬ (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
  simp only [hl2, ↓reduceIte] at hcw
  have b1 := byteAt_segk (wire p.val) at'.val bd.end.val 1 (by scalar_tac)
  rw [b1] at hcw
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step as ⟨c, hc⟩
  step as ⟨i4, hi4⟩
  step as ⟨size, hsize⟩
  have sv : size.val = 8 + 8 * byteAt (wire p.val) (at'.val + 1) := by
    rw [hsize, hi4, hc, U8.cast_Usize_val_eq, hl1, hi1]
  split
  · rename_i hbig
    have : ¬ 8 + 8 * byteAt (wire p.val) (at'.val + 1) ≤ (seg (wire p.val) at'.val bd.end.val).length := by
      rw [sl, ← sv]; scalar_tac
    simp only [this, ↓reduceDIte] at hcw
    simp only [WP.spec_ok, StepX]
  rename_i hfit
  have fit : 8 + 8 * byteAt (wire p.val) (at'.val + 1) ≤ (seg (wire p.val) at'.val bd.end.val).length := by
    rw [sl, ← sv]; scalar_tac
  simp only [fit, ↓reduceDIte] at hcw
  have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 (by scalar_tac)
  simp only [Nat.add_zero] at b0
  rw [b0, slice_seg2 _ _ _ _ (by rw [← sv]; scalar_tac) (by omega), seg_drop] at hcw
  rw [← sv] at hcw
  have hfit' : at'.val + size.val ≤ bd.end.val := by scalar_tac
  have s8 : 8 ≤ size.val := by omega
  split
  · rename_i hr
    have k43 : next.val = nhRouting := by rw [hr, ProtoIp.ipv6_ROUTING_eq]; rfl
    simp only [k43, ↓reduceIte] at hcw
    have b3 := byteAt_segk (wire p.val) (at'.val + 2) (at'.val + size.val) 1 (by omega)
    rw [b3] at hcw
    step as ⟨i5, hi5⟩
    step with idx_spec p i5 (by scalar_tac) as ⟨l3, hl3⟩
    rw [hi5] at hl3
    split
    · rename_i hne
      have : byteAt (wire p.val) (at'.val + 2 + 1) ≠ 0 := by
        rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using hne
      simp only [this, ↓reduceIte, ne_eq, not_false_eq_true] at hcw
      step as ⟨i7, hi7⟩
      simp only [StepX]
    rename_i heq
    have : byteAt (wire p.val) (at'.val + 2 + 1) = 0 := by
      rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using heq
    simp only [this, ↓reduceIte, ne_eq, not_true_eq_false] at hcw
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    step as ⟨i8, hi8⟩
    have hA : at'.val < at'.val + size.val := by omega
    have hB : at'.val + size.val ≤ bd.end.val := by omega
    simp only [StepX]
    rw [← hcw]
    simp only [ConsAt, WC, hn0, hi8, seg_drop, hA, hB, and_true]
  rename_i hnr
  have n43 : ¬ next.val = nhRouting := by
    intro e; apply hnr; rw [ProtoIp.ipv6_ROUTING_eq]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [n43, ↓reduceIte] at hcw
  have hcar : ∃ carrier, (carrier = ipv6.Carrier.HopByHop ↔ next.val = nhHopByHop) ∧
      (if next = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
        (ok carrier : Result ipv6.Carrier) := by
    by_cases hh : next = ipv6.HOP_BY_HOP
    · refine ⟨ipv6.Carrier.HopByHop, ?_, by simp [hh]⟩
      rw [hh, ProtoIp.ipv6_HOP_BY_HOP_eq]; simp; rfl
    · refine ⟨ipv6.Carrier.Destination, ?_, by simp [hh]⟩
      simp only [reduceCtorEq, false_iff]
      unfold nhHopByHop
      intro e; apply hh; rw [ProtoIp.ipv6_HOP_BY_HOP_eq]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  obtain ⟨carrier, hc, hce⟩ := hcar
  rw [hce]; simp only [bind_ok]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hopt : ipv6.options inst p i5 i6 carrier bd.base ⦃ r => OptRel r (walkOptions cfg (decide (next.val = nhHopByHop))
        at'.val bd.base.val (at'.val + 2) (seg (wire p.val) (at'.val + 2) (at'.val + size.val))).stop ⦄ := by
    have h := options_spec hrep p i5 i6 bd.base carrier (decide (next.val = nhHopByHop))
      (by simpa using hc.symm) at'.val (by scalar_tac) (by scalar_tac)
    rw [hi5, hi6] at h
    exact h
  apply WP.spec_bind hopt
  intro r hr
  cases r with
  | Err e =>
    simp only [WP.spec_ok, StepX]
  | Ok u =>
    simp only [OptRel] at hr
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    have hA : at'.val < at'.val + size.val := by omega
    have hB : at'.val + size.val ≤ bd.end.val := by omega
    simp only [StepX]
    rw [← hcw, hr]
    simp only [ConsAt, WC, hn0, hi6, seg_drop, hA, hB, and_true]

include hrep in
/-- A Fragment header. -/
theorem frag_x (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.fragment inst p bd at' ⦃ s =>
      StepX cfg p bd (WC cfg p bd nhFragment nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd nhFragment nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [nhHopByHop,
    ↓reduceIte, false_and] at hcw
  obtain ⟨s, run⟩ := fragment_answers hrep p bd at' hE h40 hpos hend
  have shown := fragment_shows hrep p bd at' hE hpos run
  rw [run, WP.spec_ok]
  have chain (fits : at'.val + 8 ≤ bd.end.val) (small : bd.payload.val ≤ 65535) := by
    have long : ¬ (seg (wire p.val) at'.val bd.end.val).length < 8 := by rw [sl]; omega
    have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 (by omega)
    simp only [Nat.add_zero] at b0
    simp only [show ¬ bd.payload.val > 65535 by omega, ↓reduceIte] at hcw
    simp only [long, ↓reduceDIte] at hcw
    rw [b0, be16_segk (wire p.val) at'.val bd.end.val 2 (by omega), seg_drop, sl] at hcw
    exact hcw
  match s with
  | .Refused _ => trivial
  | .End (.Upper _ _) => trivial
  | .Next n a f =>
    obtain ⟨rfl, atom⟩ := shown
    have hcw := chain atom.header_fits atom.payload_le
    simp only [atom.offset_zero, atom.next_nonzero, atom.more_clear, and_self, and_false, zero_ne_one,
      not_false_eq_true, ↓reduceIte] at hcw
    refine ⟨by rw [atom.next_at]; omega, by rw [atom.next_at]; exact atom.header_fits, rfl, ?_⟩
    rw [← hcw]
    simp only [ConsAt, WC, atom.next_eq, atom.next_at, and_true]
  | .End (.Fragment f) =>
    have hcw := chain shown.header_fits shown.payload_le
    have named : ¬ (be16 (wire p.val) (at'.val + 2) / 8 = 0 ∧ byteAt (wire p.val) at'.val = 0) :=
      fun both => (shown.first_chain both.1).1 both.2
    have small : ¬ (at'.val - 40) + 8 * (be16 (wire p.val) (at'.val + 2) / 8) + (bd.end.val - at'.val - 8) > 65535 := by
      have := shown.reassembled_le; omega
    have whole : ¬ (be16 (wire p.val) (at'.val + 2) % 2 = 1 ∧ (bd.end.val - at'.val - 8) % 8 ≠ 0) :=
      fun both => both.2 (by have := shown.more_aligned both.1; omega)
    simp only [named, shown.not_atomic, small, ↓reduceIte] at hcw
    refine ⟨congrArg _ shown.at_eq, ?_⟩
    rw [← hcw]
    simp [whole, OnlyAt]

/-- An Authentication Header. -/
theorem ah_x (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.ah p bd.end at' ⦃ s => StepX cfg p bd (WC cfg p bd nhAuth nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  unfold ipv6.ah
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok, StepX]
  rename_i h12
  rw [ProtoIp.ipv6_AH_eq]
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step with extsize_spec as ⟨sz, hsz⟩
  step with ahmis_eq as ⟨m, hm⟩
  split
  · simp only [WP.spec_ok, StepX]
  split
  · simp only [WP.spec_ok, StepX]
  step as ⟨i3, hi3⟩
  step with be32_spec p i3 (by scalar_tac) as ⟨spi, hspi⟩
  split
  · simp only [WP.spec_ok, StepX]
  simp only [WP.spec_ok, StepX]

/-- An ESP header. -/
theorem esp_x (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.esp p bd.end at' ⦃ s => StepX cfg p bd (WC cfg p bd 50 nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  unfold ipv6.esp
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok, StepX]
  rename_i h8
  step with be32_spec p at' (by scalar_tac) as ⟨spi, hspi⟩
  split
  · simp only [WP.spec_ok, StepX]
  simp only [WP.spec_ok, StepX]

include hrep in
/-- One step of the walk, with the headers it records. -/
theorem step_x (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step inst p bd next at' field first ⦃ s =>
      StepX cfg p bd (WC cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  unfold ipv6.step
  rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq, ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq, ProtoIp.ipv6_ESP_eq]
  split
  · simp only [WP.spec_ok, StepX]
  rename_i n59
  have n59' : next.val ≠ 59 := fun e => n59 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    simp only [WP.spec_ok, StepX]
  rename_i hnot
  have hf : next.val = 0 → first = true := by
    intro k; by_contra hf
    apply hnot
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UScalar.eq_of_val_eq (by rw [k]; rfl), by simpa using hf⟩
  split
  · rename_i hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    have hx' : next.val = 0 ∨ next.val = 60 ∨ next.val = 43 := by
      rcases hx with (h | h) | h
      · left; rw [h]; rfl
      · right; left; rw [h]; rfl
      · right; right; rw [h]; rfl
    exact ext_x hrep p bd next at' field first hE hpos hx' hf
  rename_i hnx
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnx
  obtain ⟨⟨n0, n60⟩, n43⟩ := hnx
  have n0' : next.val ≠ 0 := fun e => n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have n60' : next.val ≠ 60 := fun e => n60 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have n43' : next.val ≠ 43 := fun e => n43 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = nhFragment := by rw [h]; rfl
    rw [k]
    exact frag_x hrep p bd at' field.val first hE h40 hpos hend
  rename_i n44
  have n44' : next.val ≠ 44 := fun e => n44 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = nhAuth := by rw [h]; rfl
    rw [k]
    exact ah_x p bd at' field.val first hE hpos
  rename_i n51
  have n51' : next.val ≠ 51 := fun e => n51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = 50 := by rw [h]; rfl
    rw [k]
    exact esp_x p bd at' field.val first hE hpos
  rename_i n50
  simp only [WP.spec_ok, StepX]

end Ipv6DecodeStep
