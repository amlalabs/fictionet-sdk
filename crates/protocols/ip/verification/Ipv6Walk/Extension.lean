import Ipv6Walk.Relations

/-! # The options and Routing headers: `ipv6.extension` meets the spec's walk -/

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

include hrep in
/-- A Hop-by-Hop Options, Destination Options or Routing header. -/
theorem ext_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val)
    (hx : next.val = 0 ∨ next.val = 60 ∨ next.val = 43) (hf : next.val = 0 → first = true) :
    ipv6.extension inst p bd next at' field ⦃ s =>
      StepRel cfg p bd (WC cfg p bd next.val field.val first at'.val)
        (WL cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  have n59 : ¬ next.val = nhNoNext := by unfold nhNoNext; omega
  have hmis : ¬ (next.val = nhHopByHop ∧ ¬ first = true) := by
    unfold nhHopByHop; intro ⟨h0, h1⟩; exact h1 (hf h0)
  have hx' : next.val = nhHopByHop ∨ next.val = nhDestination ∨ next.val = nhRouting := by
    unfold nhHopByHop nhDestination nhRouting; omega
  generalize hcw : WC cfg p bd next.val field.val first at'.val = cw
  generalize hwl : WL cfg p bd next.val field.val first at'.val = wl
  unfold WC at hcw
  unfold WL at hwl
  rw [walkChain] at hcw
  rw [walkChainOptionLimit] at hwl
  simp only [n59, ↓reduceIte, hmis, hx'] at hcw hwl
  unfold ipv6.extension
  step as ⟨i, hi⟩
  split
  · rename_i hshort
    have : (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
    simp only [this, ↓reduceIte] at hcw hwl
    simp only [WP.spec_ok, StepRel, spec6]
    rw [← hcw, ← hwl]; exact ⟨refuses_one _ _ (by simp) (by simp), rfl⟩
  rename_i hlong
  have hl2 : ¬ (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
  simp only [hl2, ↓reduceIte] at hcw hwl
  have b1 := byteAt_segk (wire p.val) at'.val bd.end.val 1 (by scalar_tac)
  rw [b1] at hcw hwl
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
    simp only [this, ↓reduceDIte] at hcw hwl
    simp only [WP.spec_ok, StepRel, spec6]
    rw [← hcw, ← hwl]; exact ⟨refuses_one _ _ (by simp) (by simp [hi1]), rfl⟩
  rename_i hfit
  have fit : 8 + 8 * byteAt (wire p.val) (at'.val + 1) ≤ (seg (wire p.val) at'.val bd.end.val).length := by
    rw [sl, ← sv]; scalar_tac
  simp only [fit, ↓reduceDIte] at hcw hwl
  have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 (by scalar_tac)
  simp only [Nat.add_zero] at b0
  rw [b0, slice_seg2 _ _ _ _ (by rw [← sv]; scalar_tac) (by omega), seg_drop] at hcw hwl
  rw [← sv] at hcw hwl
  have hfit' : at'.val + size.val ≤ bd.end.val := by scalar_tac
  have s8 : 8 ≤ size.val := by omega
  split
  · rename_i hr
    have k43 : next.val = nhRouting := by rw [hr, ProtoIp.ipv6_ROUTING_eq]; rfl
    simp only [k43, ↓reduceIte] at hcw hwl
    have b3 := byteAt_segk (wire p.val) (at'.val + 2) (at'.val + size.val) 1 (by omega)
    rw [b3] at hcw hwl
    step as ⟨i5, hi5⟩
    step with idx_spec p i5 (by scalar_tac) as ⟨l3, hl3⟩
    rw [hi5] at hl3
    split
    · rename_i hne
      have : byteAt (wire p.val) (at'.val + 2 + 1) ≠ 0 := by
        rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using hne
      simp only [this, ↓reduceIte, ne_eq, not_false_eq_true] at hcw hwl
      step as ⟨i7, hi7⟩
      simp only [StepRel, spec6]
      rw [← hcw, ← hwl]; exact ⟨refuses_one _ _ (by simp) (by simp [hi7]), rfl⟩
    rename_i heq
    have : byteAt (wire p.val) (at'.val + 2 + 1) = 0 := by
      rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using heq
    simp only [this, ↓reduceIte, ne_eq, not_true_eq_false] at hcw hwl
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    step as ⟨i8, hi8⟩
    simp only [StepRel]
    rw [← hcw, ← hwl]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · simp only [WC, hn0, hi8, seg_drop]
    · intro e he; simpa [WC, hn0, hi8, seg_drop] using he
    · simp only [WL, hn0, hi8]
  rename_i hnr
  have n43 : ¬ next.val = nhRouting := by
    intro e; apply hnr; rw [ProtoIp.ipv6_ROUTING_eq]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [n43, ↓reduceIte] at hcw hwl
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
  have hopt : ipv6.options inst p i5 i6 carrier bd.base ⦃ r => OptRel r
        (walkOptions cfg (decide (next.val = nhHopByHop))
          at'.val bd.base.val (at'.val + 2) (seg (wire p.val) (at'.val + 2) (at'.val + size.val))).stop
        (optionLimitStop 8 (at'.val + 2) 0 0 (seg (wire p.val) (at'.val + 2) (at'.val + size.val))) ⦄ := by
    have h := options_spec hrep p i5 i6 bd.base carrier (decide (next.val = nhHopByHop))
      (by simpa using hc) at'.val (by scalar_tac) (by scalar_tac)
    rw [hi5, hi6] at h
    exact h
  apply WP.spec_bind hopt
  intro r hr
  cases r with
  | Err e =>
    cases e with
    | OptionLimit q =>
      simp only [OptRel] at hr
      obtain ⟨hlim, hbef⟩ := hr
      simp only [WP.spec_ok, StepRel]
      rw [← hwl, hlim]
      simp [hbef]
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ _ | JumboMalformed _ =>
      simp only [OptRel, spec6] at hr
      obtain ⟨hstop, hlim⟩ := hr
      have hn := wo_ne (cfg := cfg) (decide (next.val = nhHopByHop)) at'.val bd.base.val (size.val - 2) (at'.val + 2)
        (seg (wire p.val) (at'.val + 2) (at'.val + size.val)) (by rw [seg_length _ _ _ (by omega)]; omega)
      rw [hstop] at hn
      simp only [WP.spec_ok, StepRel, spec6]
      rw [← hcw, ← hwl]
      refine ⟨?_, ?_⟩
      · rw [hstop]
        exact refuses_one _ _ ⟨fun h => hn.1 (by rw [h]), fun h => hn.2 (by rw [h])⟩ rfl
      · cases hls : optionLimitStop 8 (at'.val + 2) 0 0 (seg (wire p.val) (at'.val + 2) (at'.val + size.val)) with
        | none => simp [hstop]
        | some rej => rw [hls] at hlim; simp [hlim]
  | Ok u =>
    simp only [OptRel] at hr
    obtain ⟨hstop, hlim⟩ := hr
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    simp only [StepRel]
    rw [← hcw, ← hwl, hstop, hlim]
    refine ⟨by rw [hi6]; omega, by rw [hi6]; omega, ?_, ?_, ?_⟩
    · simp only [WC, hn0, hi6, seg_drop]
    · intro e he; simp only [List.mem_append]; right; simpa [WC, hn0, hi6, seg_drop] using he
    · simp only [WL, hn0, hi6]

end Ipv6WalkInternal

/-- What going on from the extension header `nx` at `a` to `n` at `a'` shows (RFC 8200 4.2 to 4.6). -/
structure ExtensionProps (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nx n : U8) (a a' : Usize) : Prop where
  next_at : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))
  inside : a'.val ≤ bd.end.val
  next_eq : n.val = byteAt (wire p.val) a.val
  no_segments : nx.val = nhRouting → byteAt (wire p.val) (a.val + 3) = 0
  options_pass : nx.val ≠ nhRouting →
    (walkOptions cfg (decide (nx.val = nhHopByHop)) a.val bd.base.val (a.val + 2)
      (seg (wire p.val) (a.val + 2) a'.val)).stop = none
  options_limit : nx.val ≠ nhRouting →
    optionLimitStop 8 (a.val + 2) 0 0 (seg (wire p.val) (a.val + 2) a'.val) = none

/-- What each answer of `ipv6::extension` shows; `ext_spec` says which rule a refusal names, never that of a
malformed AH or ESP. -/
def ExtensionShows (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a : Usize) : ipv6.Step → Prop
  | .Next n a' f => f = a ∧ ExtensionProps cfg p bd nx n a a'
  | .End _ => False
  | .Refused e => ∀ at_ field, e ≠ .IpsecMalformed at_ field

include hrep in
/-- `ipv6::extension` answers, and its answer shows this much. -/
theorem extension_shows (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a field : Usize)
    (hE : bd.end.val ≤ p.length) (hpos : a.val ≤ bd.end.val) :
    ipv6.extension inst p bd nx a field ⦃ s => ExtensionShows cfg p bd nx a s ⦄ := by
  unfold ipv6.extension
  step as ⟨i, hi⟩
  split
  · simp [ExtensionShows]
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step as ⟨c, hc⟩
  step as ⟨i4, hi4⟩
  step as ⟨size, hsize⟩
  have sv : size.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by
    rw [hsize, hi4, hc, U8.cast_Usize_val_eq, hl1, hi1]
  split
  · simp [ExtensionShows]
  have fits : a.val + size.val ≤ bd.end.val := by scalar_tac
  split
  · rename_i routing
    have kind : nx.val = nhRouting := by rw [routing, ProtoIp.ipv6_ROUTING_eq]; rfl
    step as ⟨i5, hi5⟩
    step with idx_spec p i5 (by scalar_tac) as ⟨l3, hl3⟩
    rw [hi5] at hl3
    split
    · step as ⟨i7, hi7⟩
      simp [ExtensionShows]
    rename_i none_left
    step with idx_spec p a (by omega) as ⟨n0, hn0⟩
    step as ⟨i8, hi8⟩
    exact ⟨rfl, { next_at := by rw [hi8, sv], inside := by rw [hi8]; exact fits, next_eq := hn0
                  no_segments := fun _ => by rw [← hl3]; simpa using none_left
                  options_pass := fun no => absurd kind no
                  options_limit := fun no => absurd kind no }⟩
  rename_i not_routing
  have kind : nx.val ≠ nhRouting := by
    intro e; apply not_routing; rw [ProtoIp.ipv6_ROUTING_eq]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  have carried : ∃ carrier, (carrier = ipv6.Carrier.HopByHop ↔ nx.val = nhHopByHop) ∧
      (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
        (ok carrier : Result ipv6.Carrier) := by
    by_cases hh : nx = ipv6.HOP_BY_HOP
    · refine ⟨ipv6.Carrier.HopByHop, ?_, by simp [hh]⟩
      rw [hh, ProtoIp.ipv6_HOP_BY_HOP_eq]; simp; rfl
    · refine ⟨ipv6.Carrier.Destination, ?_, by simp [hh]⟩
      simp only [reduceCtorEq, false_iff]
      unfold nhHopByHop
      intro e; apply hh; rw [ProtoIp.ipv6_HOP_BY_HOP_eq]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  obtain ⟨carrier, carrier_is, chosen⟩ := carried
  rw [chosen]; simp only [bind_ok]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have read := options_spec hrep p i5 i6 bd.base carrier (decide (nx.val = nhHopByHop))
    (by simpa using carrier_is) a.val (by scalar_tac) (by scalar_tac)
  apply WP.spec_bind read
  intro r stop
  cases r with
  | Err e =>
    rw [WP.spec_ok]
    rintro at_ field rfl
    exact walkOptions_stop_ne_ipsec _ _ _ _ _ _ _ (And.left stop)
  | Ok u =>
    step with idx_spec p a (by omega) as ⟨n0, hn0⟩
    rw [hi5] at stop
    simp only [OptRel] at stop
    exact ⟨rfl, { next_at := by rw [hi6, sv], inside := by rw [hi6]; exact fits, next_eq := hn0
                  no_segments := fun routing => absurd routing kind
                  options_pass := fun _ => stop.1
                  options_limit := fun _ => stop.2 }⟩

omit hrep in
/-- The spec's walk goes on past such a header, and records it. -/
theorem walk_past_extension {p : Slice U8} {bd : ipv6.Bounds} {nx n : U8} {a a' : Usize} {first : Bool}
    (hE : bd.end.val ≤ p.length)
    (named : (nx.val = nhHopByHop ∧ first = true) ∨ nx.val = nhDestination ∨ nx.val = nhRouting)
    (ext : ExtensionProps cfg p bd nx n a a') (field : Nat) :
    (WC cfg p bd nx.val field first a.val).result = (WC cfg p bd n.val a.val false a'.val).result ∧
      ∃ e, e.pos = a.val ∧
        (WC cfg p bd nx.val field first a.val).exts = e :: (WC cfg p bd n.val a.val false a'.val).exts := by
  obtain ⟨next_at, inside, next_eq, no_segments, options_pass, -⟩ := ext
  have sl := seg_length (wire p.val) a.val bd.end.val (by simpa [Slice.length] using hE)
  have b0 := byteAt_segk (wire p.val) a.val bd.end.val 0 (by omega)
  have b1 := byteAt_segk (wire p.val) a.val bd.end.val 1 (by omega)
  rw [Nat.add_zero] at b0
  have kind : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting := named.imp_left And.left
  have goes_on : ¬ nx.val = nhNoNext := by rcases kind with h | h | h <;> rw [h] <;> decide
  have placed : ¬ (nx.val = nhHopByHop ∧ ¬ first = true) := by
    rintro ⟨is, no⟩
    rcases named with h | h | h
    · exact no h.2
    · rw [h] at is; exact absurd is (by decide)
    · rw [h] at is; exact absurd is (by decide)
  have long : ¬ (seg (wire p.val) a.val bd.end.val).length < 2 := by rw [sl]; omega
  have fits : 8 + 8 * byteAt (wire p.val) (a.val + 1) ≤ (seg (wire p.val) a.val bd.end.val).length := by
    rw [sl]; omega
  have rest : (seg (wire p.val) a.val bd.end.val).drop (8 + 8 * byteAt (wire p.val) (a.val + 1)) =
      seg (wire p.val) a'.val bd.end.val := by rw [seg_drop, next_at]
  generalize walked : WC cfg p bd nx.val field first a.val = cw
  unfold WC at walked
  rw [walkChain] at walked
  simp only [goes_on, ↓reduceIte, placed, kind, long] at walked
  rw [b1] at walked
  simp only [fits, ↓reduceDIte] at walked
  rw [b0, slice_seg2 _ _ _ _ (by omega) (by omega), rest, ← next_at, ← next_eq] at walked
  by_cases routing : nx.val = nhRouting
  · have b3 := byteAt_segk (wire p.val) (a.val + 2) a'.val 1 (by omega)
    rw [show a.val + 2 + 1 = a.val + 3 by omega, no_segments routing] at b3
    simp only [routing, ↓reduceIte, b3, ne_eq, not_true_eq_false] at walked
    rw [← walked]
    exact ⟨rfl, _, rfl, rfl⟩
  · simp only [routing, ↓reduceIte, options_pass routing] at walked
    rw [← walked]
    exact ⟨rfl, _, rfl, rfl⟩

end Ipv6Walk
