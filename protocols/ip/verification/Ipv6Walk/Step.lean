import Ipv6Walk.Extension
import Ipv6Walk.Fragment

/-! # One step of the IPv6 walk, and the whole walk, against the spec's walk -/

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

/-- An Authentication Header. -/
theorem ah_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.ah p bd.end at' ⦃ s => StepRel cfg p bd (WC cfg p bd nhAuth nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd nhAuth nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [
    nhAuth, ↓reduceIte, false_and] at hcw
  unfold ipv6.ah
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h12
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 12 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [ahMeaning, this, spec6])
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
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    have hn : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = false := by
      simp only [ahMeaning, ← szv]
      rcases this with h | h
      · simp [show ¬ sz.val ≥ 12 by omega]
      · simp [h]
    simp [hn, spec6]
  rename_i hok
  rw [hm] at hok
  have hal : 12 ≤ sz.val ∧ sz.val % 8 = 0 := by
    simp at hok; omega
  split
  · rename_i hbig
    have : ¬ sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    simp [ahMeaning, ← szv, this, spec6]
  rename_i hfit
  have fit : sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
  step as ⟨i3, hi3⟩
  step with be32_spec p i3 (by scalar_tac) as ⟨spi, hspi⟩
  rw [hi3, ← b4] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 4 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    simp [ahMeaning, this, spec6]
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 4 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel]; rw [← hcw]
  have hs : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp only [ahMeaning, ← szv]
    simp [l12, hal.1, fit, this, hal.2]
  simp [hs, tailSpec]

/-- An ESP header. -/
theorem esp_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.esp p bd.end at' ⦃ s => StepRel cfg p bd (WC cfg p bd 50 nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd 50 nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [
    ↓reduceIte, false_and] at hcw
  unfold ipv6.esp
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h8
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [espMeaning, this, spec6])
  rename_i h8
  have l8 : (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
  have b0 := be32_segk (wire p.val) at'.val bd.end.val 0 (by omega)
  simp only [Nat.add_zero] at b0
  step with be32_spec p at' (by scalar_tac) as ⟨spi, hspi⟩
  rw [← b0] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 0 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [espMeaning, this, spec6])
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 0 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel]; rw [← hcw]
  have hs : (espMeaning (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp [espMeaning, l8, this]
  simp [hs, tailSpec, ProtoIp.ipv6_ESP_eq]

include hrep hup in
/-- One step of the walk is one step of `walkChain`. -/
theorem step_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step inst p bd next at' field first ⦃ s =>
      StepRel cfg p bd (WC cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  unfold ipv6.step
  rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq, ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq, ProtoIp.ipv6_ESP_eq]
  have nb := bits_lt next
  split
  · rename_i h
    have k : next.val = 59 := by rw [h]; rfl
    simp only [WP.spec_ok, StepRel, WC]
    rw [walkChain]; simp [nhNoNext, k, tailSpec]
  rename_i n59
  have n59' : next.val ≠ 59 := fun e => n59 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hf⟩ := h
    have k : next.val = 0 := by rw [h0]; rfl
    simp only [WP.spec_ok, StepRel, WC]
    rw [walkChain]
    exact refuses_one _ _ (by simp [spec6]) (by simp [nhNoNext, nhHopByHop, k, hf, spec6])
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
    exact ah_spec p bd at' field.val first hE hpos
  rename_i n51
  have n51' : next.val ≠ 51 := fun e => n51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = 50 := by rw [h]; rfl
    rw [k]
    exact esp_spec p bd at' field.val first hE hpos
  rename_i n50
  have n50' : next.val ≠ 50 := fun e => n50 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [WP.spec_ok, StepRel, WC]
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, n59', n0', n60', n43', n44',
    n51', n50', tailSpec, hup]

include hrep hup in
/-- The walk's loop: each step after the first is `walkChain`'s next. -/
theorem loop_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nh nhPos : Nat) (first : Bool) (pos : Nat) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - pos ≤ n → 40 ≤ pos → pos ≤ bd.end.val →
      StepRel cfg p bd (WC cfg p bd nh nhPos first pos) pos going →
      ipv6.walk_loop inst going p bd nx a f fst ⦃ r => match r.2 with
        | .Next _ _ _ => False
        | .End t => (WC cfg p bd nh nhPos first pos).result = .ok (tailSpec t)
        | .Refused e => Refuses (WC cfg p bd nh nhPos first pos) (spec6 e) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      simp only [StepRel] at hrel; omega
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
  | succ n ih =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      simp only [StepRel] at hrel
      obtain ⟨hlt, hle', hres, hsoft⟩ := hrel
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_spec hrep hup p bd n' a' f' false hE (by omega) hle' hend)
      intro g hg
      have := ih g n'.val f'.val false a'.val n' a' f' false (by omega) (by omega) hle' hg
      apply WP.spec_mono this
      intro r hr
      split
      · rename_i heq; rw [heq] at hr; exact hr
      · rename_i t heq; rw [heq] at hr; simp only at hr; rw [← hres, hr]
      · rename_i e heq; rw [heq] at hr; simp only at hr
        obtain ⟨hr, hn⟩ := hr
        refine ⟨?_, hn⟩
        rcases hr with h | ⟨es, h1, h2⟩
        · exact Or.inl (hsoft _ h)
        · exact Or.inr ⟨es, by rw [← hres, h1], h2⟩
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel

include hrep hup in
/-- The walk over the headers after the fixed header is `walkChain` from the
IPv6 header's Next Header. -/
theorem walk_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.walk inst p bd ⦃ r => match r with
      | .Ok (t, _) => (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40).result = .ok (tailSpec t)
      | .Err e => Refuses (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40) (spec6 e) ⦄ := by
  unfold ipv6.walk
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nx, hnx⟩
  rw [ProtoIp.ipv6_HEADER_eq]
  apply WP.spec_bind (step_spec hrep hup p bd nx 40#usize 6#usize true hE (by simp) (by simpa using h40) hend)
  intro g hg
  have := loop_spec hrep hup p bd hE hend (bd.end.val - 40) g nx.val 6 true 40 nx 40#usize 6#usize true
    (by omega) (le_refl _) h40 (by simpa using hg)
  apply WP.spec_bind this
  intro r hr
  obtain ⟨fld, g1⟩ := r
  simp only at hr
  rw [hnx] at hr
  cases g1 with
  | Next _ _ _ => exact hr.elim
  | End t => simpa using hr
  | Refused e => simpa using hr

end Ipv6WalkInternal

/-! ## What one step shows -/

/-- `ipv6::ah` and `ipv6::esp` end the walk at the header or refuse it. -/
def IpsecShows : ipv6.Step → Prop
  | .End (.Ipsec _ _) => True
  | .Refused _ => True
  | _ => False

theorem ah_shows (p : Slice U8) (e a : Usize) (hE : e.val ≤ p.length) (hpos : a.val ≤ e.val) :
    ipv6.ah p e a ⦃ s => IpsecShows s ⦄ := by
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

theorem esp_shows (p : Slice U8) (e a : Usize) (hpos : a.val ≤ e.val) :
    ipv6.esp p e a ⦃ s => IpsecShows s ⦄ := by
  unfold ipv6.esp
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok, IpsecShows]
  step with be32_spec p a (by scalar_tac) as ⟨spi, hspi⟩
  split <;> simp only [WP.spec_ok, IpsecShows]

/-- What each answer of `ipv6::step` at the header `nx` at `a` shows; `step_spec` gives the spec's walk for it. -/
def StepShows (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a : Usize) (first : Bool) :
    ipv6.Step → Prop
  | .Next n a' f => f = a ∧
      ((((nx.val = nhHopByHop ∧ first = true) ∨ nx.val = nhDestination ∨ nx.val = nhRouting) ∧
          ExtensionProps cfg p bd nx n a a') ∨
        (nx.val = nhFragment ∧ FragAtomProps p bd n a a'))
  | .End (.Fragment f) => nx.val = nhFragment ∧ FragEndProps cfg p bd a f
  | .End (.Upper pr at_) => pr = nx ∧ at_ = a ∧ nx.val ≠ 50 ∧ nx.val ≠ nhAuth
  | _ => True

include hrep in
private theorem step_walks (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : a.val ≤ bd.end.val) :
    Walks (ipv6.step inst p bd nx a field first) (StepShows cfg p bd nx a first)
      (40 ≤ a.val ∧ bd.end.val = 40 + bd.payload.val) := by
  have ipsec : ∀ s, IpsecShows s → StepShows cfg p bd nx a first s := by
    intro s shown
    match s with
    | .End (.Ipsec _ _) => trivial
    | .Refused _ => trivial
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
    | .Refused _ => trivial
  split
  · rename_i kind
    have named : nx.val = nhFragment := by rw [kind]; rfl
    refine ⟨fun s run => ?_, fun ⟨h40, hend⟩ => fragment_answers hrep p bd a hE h40 hpos hend⟩
    have shown := fragment_shows hrep p bd a hE hpos run
    match s with
    | .Next _ _ _ => exact ⟨shown.1, Or.inr ⟨named, shown.2⟩⟩
    | .End (.Fragment _) => exact ⟨named, shown⟩
    | .Refused _ => trivial
  split
  · exact walks_mono (walks_of_spec (ah_shows p bd.end a hE hpos)) ipsec
  rename_i not_ah
  split
  · exact walks_mono (walks_of_spec (esp_shows p bd.end a hpos)) ipsec
  rename_i not_esp
  exact walks_ok ⟨rfl, rfl, num not_esp, num not_ah⟩

include hrep in
/-- Whatever `ipv6::step` answers, `StepShows` says what it means. -/
theorem step_shows (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : a.val ≤ bd.end.val) {s : ipv6.Step}
    (run : ipv6.step inst p bd nx a field first = ok s) : StepShows cfg p bd nx a first s :=
  (step_walks hrep p bd nx a field first hE hpos).1 s run

include hrep in
/-- Past the fixed header of a packet whose end agrees with its Payload Length, it answers. -/
theorem step_answers (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hpos : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) : ∃ s, ipv6.step inst p bd nx a field first = ok s :=
  (step_walks (cfg := cfg) hrep p bd nx a field first hE hpos).2 ⟨h40, hend⟩

end Ipv6Walk
