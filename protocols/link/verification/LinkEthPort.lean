import LinkEthEncode

/-! # Encoding at a port: the DEI bit (IEEE 802.1Q-2014 clause 6.9.3)

`ethernet::encode_at_port` sets the DEI bit of the request's tag to
drop_eligible when the port's Use_DEI is true and to zero when it is false,
then encodes as `encode` does. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link LinkEthEncode CodecMeaning

namespace LinkEthPort

/-- The tag control field with its DEI bit set to `d`. -/
def setDei (c : U16) (d : Bool) : U16 := if d then c ||| 4096#u16 else c &&& ~~~ 4096#u16

theorem with_dei_spec (c : U16) (d : Bool) : ethernet.with_dei c d = ok (setDei c d) := by
  unfold ethernet.with_dei setDei
  rw [ethernet.DEI]
  cases d <;> simp [lift]

theorem client_of_spec (c : ethernet.Client) : ethernet.client_of c = ok c := by
  cases c <;> rfl

/-- The request `encode_at_port` encodes. -/
def atPort (r : ethernet.Request) (d : Bool) : ethernet.Request :=
  { r with tag := r.tag.map fun c => setDei c d }

theorem encode_at_port_eq (r : ethernet.Request) (useDei de : Bool) :
    ethernet.encode_at_port r useDei de = ethernet.encode (atPort r (useDei && de)) := by
  unfold ethernet.encode_at_port atPort
  cases useDei <;> cases h : r.tag <;>
    simp [with_dei_spec, client_of_spec, bind_ok]

theorem bit4096 (i : Nat) : (4096#u16 : U16).bv.getLsbD i = decide (i = 12) := by
  rw [BitVec.getLsbD, show (4096#u16 : U16).bv.toNat = 2 ^ 12 from rfl, Nat.testBit_two_pow]
  by_cases h : i = 12
  · subst h; rfl
  · simp only [decide_eq_decide]
    omega

theorem setDei_bit (c : U16) (d : Bool) (i : Nat) (hi : i < 16) :
    (setDei c d).val.testBit i = if i = 12 then d else c.val.testBit i := by
  rw [← UScalar.bv_toNat, ← UScalar.bv_toNat, ← BitVec.getLsbD, ← BitVec.getLsbD]
  unfold setDei
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, UScalar.bv_and, UScalar.bv_not,
      BitVec.getLsbD_and, BitVec.getLsbD_not, bit4096]
    by_cases h : i = 12 <;> simp [h, hi]
  · simp only [↓reduceIte, UScalar.bv_or, BitVec.getLsbD_or, bit4096]
    by_cases h : i = 12 <;> simp [h]

theorem mod_eq_of_bits (x y k : Nat) (h : ∀ j < k, x.testBit j = y.testBit j) :
    x % 2 ^ k = y % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < k
  · simp [hj, h j hj]
  · simp [hj]

theorem tci_pcp (v : U16) : ((LinkEthDecode.tci v).pcp).val = v.val / 2 ^ 13 % 2 ^ 3 := by
  simp only [LinkEthDecode.tci, Link.Eth.tciOf]
  omega

theorem tci_vid (v : U16) : ((LinkEthDecode.tci v).vid).val = v.val % 2 ^ 12 := by
  have := v.hBounds
  simp only [LinkEthDecode.tci, Link.Eth.tciOf]
  omega

theorem tci_dei (v : U16) : (LinkEthDecode.tci v).dei = v.val.testBit 12 := by
  simp only [LinkEthDecode.tci, Link.Eth.tciOf, Nat.testBit_eq_decide_div_mod_eq]
  rw [show v.val / 256 / 16 = v.val / 2 ^ 12 by omega]
  cases h : (v.val / 2 ^ 12 % 2 == 1) <;> simp_all

/-- Setting the DEI bit keeps PCP and VID and makes DEI the bit set. -/
theorem tci_setDei (c : U16) (d : Bool) :
    (LinkEthDecode.tci (setDei c d)).pcp = (LinkEthDecode.tci c).pcp ∧
      (LinkEthDecode.tci (setDei c d)).vid = (LinkEthDecode.tci c).vid ∧
      (LinkEthDecode.tci (setDei c d)).dei = d := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩
  · rw [tci_pcp, tci_pcp]
    have hx : (setDei c d).val / 2 ^ 13 % 2 ^ 3 = c.val / 2 ^ 13 % 2 ^ 3 := by
      apply mod_eq_of_bits
      intro j hj
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, setDei_bit c d _ (by omega)]
      simp only [show ¬ (j + 13 = 12) by omega, ↓reduceIte]
    exact hx
  · rw [tci_vid, tci_vid]
    apply mod_eq_of_bits
    intro j hj
    rw [setDei_bit c d _ (by omega)]
    simp only [show ¬ (j = 12) by omega, ↓reduceIte]
  · rw [tci_dei, setDei_bit c d 12 (by decide)]
    rfl

/-- A request matches `r` at the port: its addresses, client and the PCP and
VID of its tag are `r`'s; its DEI is free. -/
def Matches (r : ethernet.Request) (q : Link.Eth.Request) : Prop :=
  q.dst = (requestOf r).dst ∧ q.src = (requestOf r).src ∧ q.body = (requestOf r).body ∧
    q.tag.map (fun t => (t.pcp, t.vid)) = (requestOf r).tag.map (fun t => (t.pcp, t.vid))

theorem matches_atPort (r : ethernet.Request) (d : Bool) : Matches r (requestOf (atPort r d)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [requestOf, atPort, Option.map_map]
  cases r.tag with
  | none => rfl
  | some c =>
    obtain ⟨hp, hv, -⟩ := tci_setDei c d
    simp only [Option.map_some, Function.comp, hp, hv]

theorem atPort_dei (r : ethernet.Request) (d : Bool) :
    ∀ t, (requestOf (atPort r d)).tag = some t → t.dei = d := by
  intro t ht
  simp only [requestOf, atPort, Option.map_map] at ht
  cases hr : r.tag with
  | none => rw [hr] at ht; simp at ht
  | some c =>
    rw [hr] at ht
    simp only [Option.map_some, Option.some.injEq] at ht
    rw [← ht]
    exact (tci_setDei c d).2.2

/-- A request that matches `r` and whose DEI is `d` is the one
`encode_at_port` encodes. -/
theorem matches_unique (r : ethernet.Request) (d : Bool) (q : Link.Eth.Request) (hm : Matches r q)
    (hd : ∀ t, q.tag = some t → t.dei = d) : q = requestOf (atPort r d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  obtain ⟨g1, g2, g3, g4⟩ := matches_atPort r d
  rcases q with ⟨qd, qs, qt, qb⟩
  simp only at h1 h2 h3 h4 hd
  have hd' := atPort_dei r d
  rcases ht : (requestOf (atPort r d)).tag with _ | t'
  · rw [ht] at g4
    rw [← g4] at h4
    cases qt with
    | none =>
      show (⟨qd, qs, none, qb⟩ : Link.Eth.Request) = ⟨_, _, _, _⟩
      rw [← ht]; congr
    | some t => simp at h4
  · rw [ht] at g4
    rw [← g4] at h4
    cases qt with
    | none => simp at h4
    | some t =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
      have htd := hd t rfl
      have htd' := hd' t' ht
      have : t = t' := by
        rcases t with ⟨p1, d1, v1⟩
        rcases t' with ⟨p2, d2, v2⟩
        simp only at h4 htd htd'
        rw [h4.1, h4.2, htd, htd']
      show (⟨qd, qs, some t, qb⟩ : Link.Eth.Request) = _
      rw [this, ← ht]
      congr

/-- `encode_at_port` against IEEE 802.1Q clause 6.9.3: it refuses exactly
the requests no frame encodes at the port, and otherwise writes a frame of
the request, its DEI the port's Use_DEI and drop_eligible allow. -/
theorem encode_at_port_refines (r : ethernet.Request) (useDei de : Bool) :
    ∃ out, ethernet.encode_at_port r useDei de = ok out ∧ match out with
      | none => ∀ q b, Matches r q → ¬ Link.Eth.EncodesAtPort de q b useDei
      | some e => ∃ q b, Matches r q ∧ Link.Eth.EncodesAtPort de q b useDei ∧
          Writes frameEmitter e (b.map Link.toWire) := by
  rw [encode_at_port_eq]
  obtain ⟨out, ho, hv⟩ := encode_refines (atPort r (useDei && de))
  refine ⟨out, ho, ?_⟩
  cases out with
  | none =>
    intro q b hm hq
    apply hv
    refine ⟨b, ?_⟩
    rw [← matches_unique r _ q hm hq.2]
    exact hq.1
  | some e =>
    obtain ⟨hvalid, hw⟩ := hv
    exact ⟨_, _, matches_atPort r _, ⟨canonical_encodes _ hvalid, atPort_dei r _⟩, hw⟩

end LinkEthPort
