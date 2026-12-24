import Ipv6Walk.Extension
import Ipv6Walk.Fragment

/-! # One step of the IPv6 walk against the spec's walk -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

open Ipv6WalkInternal

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

namespace Ipv6WalkInternal

include hup in
/-- An Authentication Header. -/
theorem ah_spec (p : Slice U8) (bd : ipv6.Bounds) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.ah p bd.end at' field ⦃ s =>
      StepRel cfg p bd (WC cfg p bd nhAuth field.val first at'.val)
        (WL cfg p bd nhAuth field.val first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  have hwl : WL cfg p bd nhAuth field.val first at'.val = none := by
    unfold WL; rw [walkChainOptionLimit]; simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
  generalize hcw : WC cfg p bd nhAuth field.val first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [
    nhAuth, hup, not_true, and_false, ↓reduceIte, false_and] at hcw
  unfold ipv6.ah
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h12
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 12 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, hwl]
    exact ⟨refuses_one _ _ (by simp) (by simp [ahMeaning, this]), rfl⟩
  rename_i h12
  have l12 : (seg (wire p.val) at'.val bd.end.val).length ≥ 12 := by rw [← iv]; scalar_tac
  have b1 := byteAt_segk (wire p.val) at'.val bd.end.val 1 (by omega)
  have b4 := be32_segk (wire p.val) at'.val bd.end.val 4 (by omega)
  rw [ProtoIp.ipv6_AH_eq]
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step with extsize_spec as ⟨sz, hsz⟩
  step with ahmis_eq as ⟨m, hm⟩
  have szv : sz.val = (byteAt (seg (wire p.val) at'.val bd.end.val) 1 + 2) * 4 := by
    rw [hsz, b1, hl1, hi1]; simp [extSize, nhFragment, nhAuth]
  have k51 : (51#u8 : U8).val = 51 := rfl
  split
  · rename_i hmis
    rw [hm] at hmis
    have : sz.val < 12 ∨ sz.val % 8 ≠ 0 := by simpa [k51] using hmis
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, hwl]
    refine ⟨refuses_one _ _ (by simp) ?_, rfl⟩
    have hn : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = false := by
      simp only [ahMeaning, ← szv]
      rcases this with h | h
      · simp [show ¬ sz.val ≥ 12 by omega]
      · simp [h]
    simp [hn]
  rename_i hok
  rw [hm] at hok
  have hal : 12 ≤ sz.val ∧ sz.val % 8 = 0 := by
    simp at hok; omega
  split
  · rename_i hbig
    have : ¬ sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, hwl]
    refine ⟨refuses_one _ _ (by simp) ?_, rfl⟩
    simp [ahMeaning, ← szv, this]
  rename_i hfit
  have fit : sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
  step as ⟨i3, hi3⟩
  step with be32_spec p i3 (by scalar_tac) as ⟨spi, hspi⟩
  rw [hi3, ← b4] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 4 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, hwl]
    refine ⟨refuses_one _ _ (by simp) ?_, rfl⟩
    simp [ahMeaning, this]
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 4 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel]; rw [← hcw, hwl]
  have hs : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp only [ahMeaning, ← szv]
    simp [l12, hal.1, fit, this, hal.2]
  exact ⟨by simp [hs, tailSpec], rfl⟩

include hup in
/-- An ESP header. -/
theorem esp_spec (p : Slice U8) (bd : ipv6.Bounds) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.esp p bd.end at' field ⦃ s =>
      StepRel cfg p bd (WC cfg p bd 50 field.val first at'.val)
        (WL cfg p bd 50 field.val first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  have hwl : WL cfg p bd 50 field.val first at'.val = none := by
    unfold WL; rw [walkChainOptionLimit]; simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment]
  generalize hcw : WC cfg p bd 50 field.val first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [
    hup, not_true, and_false, ↓reduceIte, false_and] at hcw
  unfold ipv6.esp
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h8
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, hwl]
    exact ⟨refuses_one _ _ (by simp) (by simp [espMeaning, this]), rfl⟩
  rename_i h8
  have l8 : (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
  have b0 := be32_segk (wire p.val) at'.val bd.end.val 0 (by omega)
  simp only [Nat.add_zero] at b0
  step with be32_spec p at' (by scalar_tac) as ⟨spi, hspi⟩
  rw [← b0] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 0 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, hwl]
    exact ⟨refuses_one _ _ (by simp) (by simp [espMeaning, this]), rfl⟩
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 0 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel]; rw [← hcw, hwl]
  have hs : (espMeaning (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp [espMeaning, l8, this]
  exact ⟨by simp [hs, tailSpec, ProtoIp.ipv6_ESP_eq], rfl⟩

include hrep hup in
/-- One step of the walk is one step of `walkChain` and `walkChainOptionLimit`. -/
theorem step_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step inst p bd next at' field first ⦃ s =>
      StepRel cfg p bd (WC cfg p bd next.val field.val first at'.val)
        (WL cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  unfold ipv6.step
  rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq, ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq, ProtoIp.ipv6_ESP_eq]
  have nb := bits_lt next
  split
  · rename_i h
    have k : next.val = 59 := by rw [h]; rfl
    simp only [WP.spec_ok, StepRel, WC, WL]
    rw [walkChain, walkChainOptionLimit]; simp [nhNoNext, k, tailSpec]
  rename_i n59
  have n59' : next.val ≠ 59 := fun e => n59 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hf⟩ := h
    have k : next.val = 0 := by rw [h0]; rfl
    simp only [WP.spec_ok, StepRel, WC, WL, spec6]
    rw [walkChain, walkChainOptionLimit]
    exact ⟨refuses_one _ _ (by simp) (by simp [nhNoNext, nhHopByHop, k, hf]),
      by simp [nhNoNext, nhHopByHop, k, hf]⟩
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
    exact ext_spec hrep p bd next at' field first hE hpos hx' hf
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
    exact frag_spec hrep p bd at' field.val first hE h40 hpos hend
  rename_i n44
  have n44' : next.val ≠ 44 := fun e => n44 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = nhAuth := by rw [h]; rfl
    rw [k]
    exact ah_spec hup p bd at' field first hE hpos
  rename_i n51
  have n51' : next.val ≠ 51 := fun e => n51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = 50 := by rw [h]; rfl
    rw [k]
    exact esp_spec hup p bd at' field first hE hpos
  rename_i n50
  have n50' : next.val ≠ 50 := fun e => n50 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [WP.spec_ok, StepRel, WC, WL]
  rw [walkChain, walkChainOptionLimit]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, n59', n0', n60', n43', n44',
    n51', n50', tailSpec, hup]

end Ipv6WalkInternal

/-! ## What one step shows -/

/-- `ipv6::ah` and `ipv6::esp` end the walk at the header, or refuse it as malformed with the field that names it. -/
def IpsecShows (field : Usize) : ipv6.Step → Prop
  | .End (.Ipsec _ _) => True
  | .Refused (.IpsecMalformed _ named) => named = field
  | _ => False

theorem ah_shows (p : Slice U8) (e a field : Usize) (hE : e.val ≤ p.length) (hpos : a.val ≤ e.val) :
    ipv6.ah p e a field ⦃ s => IpsecShows field s ⦄ := by
  unfold ipv6.ah
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok, IpsecShows]
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step with extsize_spec as ⟨sz, hsz⟩
  step with ahmis_eq as ⟨m, hm⟩
  split
  · simp only [WP.spec_ok, IpsecShows]
  split
  · simp only [WP.spec_ok, IpsecShows]
  step as ⟨i3, hi3⟩
  step with be32_spec p i3 (by scalar_tac) as ⟨spi, hspi⟩
  split <;> simp only [WP.spec_ok, IpsecShows]

theorem esp_shows (p : Slice U8) (e a field : Usize) (hpos : a.val ≤ e.val) :
    ipv6.esp p e a field ⦃ s => IpsecShows field s ⦄ := by
  unfold ipv6.esp
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok, IpsecShows]
  step with be32_spec p a (by scalar_tac) as ⟨spi, hspi⟩
  split <;> simp only [WP.spec_ok, IpsecShows]

/-- What each answer of `ipv6::step` at the header `nx` at `a`, named by the field at `field`, shows; `step_spec`
gives the spec's walk for it. -/
def StepShows (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a field : Usize) (first : Bool) :
    ipv6.Step → Prop
  | .Next n a' f => f = a ∧
      ((((nx.val = nhHopByHop ∧ first = true) ∨ nx.val = nhDestination ∨ nx.val = nhRouting) ∧
          ExtensionProps cfg p bd nx n a a') ∨
        (nx.val = nhFragment ∧ FragAtomProps p bd n a a'))
  | .End (.Fragment f) => nx.val = nhFragment ∧ FragEndProps cfg p bd a f
  | .End (.Upper pr at_) => pr = nx ∧ at_ = a ∧ nx.val ≠ 50 ∧ nx.val ≠ nhAuth
  | .End (.Ipsec _ _) => nx.val = nhAuth ∨ nx.val = 50
  | .Refused (.IpsecMalformed _ named) => named = field ∧ (nx.val = nhAuth ∨ nx.val = 50)
  | _ => True

include hrep in
private theorem step_walks (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : a.val ≤ bd.end.val) :
    Walks (ipv6.step inst p bd nx a field first) (StepShows cfg p bd nx a field first)
      (40 ≤ a.val ∧ bd.end.val = 40 + bd.payload.val) := by
  have ipsec (kind : nx.val = nhAuth ∨ nx.val = 50) : ∀ s, IpsecShows field s → StepShows cfg p bd nx a field first s := by
    intro s shown
    cases s with
    | Next _ _ _ => exact shown.elim
    | End t => cases t with
      | Ipsec _ _ => exact kind
      | _ => exact shown.elim
    | Refused e => cases e with
      | IpsecMalformed _ _ => exact ⟨shown, kind⟩
      | _ => exact shown.elim
  have refused {e : ipv6.Error} (other : ∀ at_ named, e ≠ .IpsecMalformed at_ named) :
      StepShows cfg p bd nx a field first (.Refused e) := by
    cases e with
    | IpsecMalformed _ _ => exact (other _ _ rfl).elim
    | _ => trivial
  have num {k : U8} (no : ¬ nx = k) : nx.val ≠ k.val := fun e => no (UScalar.eq_of_val_eq e)
  unfold ipv6.step
  rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq,
    ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq, ProtoIp.ipv6_ESP_eq]
  split
  · exact walks_ok trivial
  split
  · exact walks_ok trivial
  rename_i placed
  split
  · rename_i kind
    have named : (nx.val = nhHopByHop ∧ first = true) ∨ nx.val = nhDestination ∨ nx.val = nhRouting := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at kind
      rcases kind with (h | h) | h
      · exact Or.inl ⟨by rw [h]; rfl, by simpa [h] using placed⟩
      · exact Or.inr (Or.inl (by rw [h]; rfl))
      · exact Or.inr (Or.inr (by rw [h]; rfl))
    refine walks_mono (walks_of_spec (extension_shows hrep p bd nx a field hE hpos)) fun s shown => ?_
    match s with
    | .Next _ _ _ => exact ⟨shown.1, Or.inl ⟨named, shown.2⟩⟩
    | .Refused _ => exact refused shown
  split
  · rename_i kind
    have named : nx.val = nhFragment := by rw [kind]; rfl
    refine ⟨fun s run => ?_, fun ⟨h40, hend⟩ => fragment_answers hrep p bd a hE h40 hpos hend⟩
    have shown := fragment_shows hrep p bd a hE hpos run
    match s with
    | .Next _ _ _ => exact ⟨shown.1, Or.inr ⟨named, shown.2⟩⟩
    | .End (.Fragment _) => exact ⟨named, shown⟩
    | .Refused _ => exact refused shown
  split
  · rename_i kind
    exact walks_mono (walks_of_spec (ah_shows p bd.end a field hE hpos)) (ipsec (.inl (by rw [kind]; rfl)))
  rename_i not_ah
  split
  · rename_i kind
    exact walks_mono (walks_of_spec (esp_shows p bd.end a field hpos)) (ipsec (.inr (by rw [kind]; rfl)))
  rename_i not_esp
  exact walks_ok ⟨rfl, rfl, num not_esp, num not_ah⟩

include hrep in
/-- Whatever `ipv6::step` answers, `StepShows` says what it means. -/
theorem step_shows (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : a.val ≤ bd.end.val) {s : ipv6.Step}
    (run : ipv6.step inst p bd nx a field first = ok s) : StepShows cfg p bd nx a field first s :=
  (step_walks hrep p bd nx a field first hE hpos).1 s run

/-- The spec's walk records no extension header at an AH or ESP. -/
theorem ipsec_exts (p : Slice U8) (bd : ipv6.Bounds) {nh : Nat} (ipsec : nh = nhAuth ∨ nh = 50)
    (nhPos : Nat) (first : Bool) (pos : Nat) : (WC cfg p bd nh nhPos first pos).exts = [] := by
  unfold WC
  rw [walkChain.eq_def]
  rcases ipsec with rfl | rfl <;>
    simp only [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, Nat.reduceEqDiff, false_and,
      or_false, ↓reduceIte] <;> split_ifs <;> rfl

end Ipv6Walk
