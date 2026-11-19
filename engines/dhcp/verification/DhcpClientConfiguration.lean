import DhcpClientConfigure

/-! # `configure` is `configured`

The configuration the client builds from a received message, read as the
spec reads it (`configuration`), is `configured c` of that message with
the client's address in `yiaddr` (RFC 2131 sections 3.5, 4.4.1 and
4.4.3; RFC 2132 sections 8.4 and 9.13; RFC 1122 section 3.3.6):

* the message's configuration parameters, vendor information only when
  the vendor in effect is recognized (`kept`);
* then the fallback parameters with no kept parameter of the same code;
* then, when neither carries a broadcast address and a subnet mask is
  known (the message's, else the first fallback one), the broadcast
  address of the address under that mask.

The Rust keeps the first part as the message itself, the second as the
set of covered codes, and the third as the derived broadcast address;
`configure_spec` proves the three parts are `configured`'s list. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-! ## Lists -/

/-- Every parameter of a wire message has a configuration code. -/
theorem parametersOfWire_code {w : Dhcp.Message} {p : DhcpEngineSpec.Parameter}
    (h : p ∈ DhcpEngineSpec.Interface.parametersOfWire w) :
    DhcpEngineSpec.configurationCode p.code = true := by
  unfold DhcpEngineSpec.Interface.parametersOfWire at h
  obtain ⟨n, -, hf⟩ := List.mem_filterMap.mp h
  simp only at hf
  split at hf
  · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hf
    assumption
  · cases hf

theorem bne_w8 (x y : U8) : (x != y) = (w8 x != w8 y) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq]
  exact not_congr ⟨fun h => by rw [h], w8_inj⟩

/-- The kept parameters with code `y`: those of the message, vendor
information only when the vendor is recognized. -/
theorem kept_any {P : List DhcpEngineSpec.Parameter} (V : Bool)
    (hP : ∀ q ∈ P, DhcpEngineSpec.configurationCode q.code = true) (y : UInt8) :
    (P.filter (kept V)).any (fun q => q.code == y) =
      ((y != 43 || V) && P.any (fun q => q.code == y)) := by
  rw [List.any_filter]
  cases hv : (y != 43 || V)
  · rw [Bool.false_and, List.any_eq_false]
    intro q hq e
    simp only [kept, Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨-, h43⟩, rfl⟩ := e
    rw [hv] at h43
    cases h43
  · rw [Bool.true_and, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨q, hq, e⟩
      simp only [Bool.and_eq_true] at e
      exact ⟨q, hq, e.2⟩
    · rintro ⟨q, hq, e⟩
      refine ⟨q, hq, ?_⟩
      have hy : q.code = y := by simpa using e
      have hc := hP q hq
      rw [hy] at hc
      simp only [kept, hy, hv, hc, Bool.and_self, beq_self_eq_true]

/-- For the code of a fallback row, the set `covered_codes` builds has it
exactly when a kept parameter of the message has it. -/
theorem has_covered {cov : Codes} {rfb : List Parameter} {P : List DhcpEngineSpec.Parameter}
    {V : Bool} (hc : ∀ y, has cov y = rfb.any (fun p => w8 p.code == y && coveredBy P V p))
    (hP : ∀ q ∈ P, DhcpEngineSpec.configurationCode q.code = true)
    {p : Parameter} (hp : p ∈ rfb) :
    has cov (w8 p.code) = (P.filter (kept V)).any (fun q => q.code == w8 p.code) := by
  rw [hc, kept_any V hP]
  have e : ∀ p' : Parameter, (w8 p'.code == w8 p.code && coveredBy P V p') =
      (w8 p'.code == w8 p.code && ((w8 p.code != 43 || V) &&
        P.any (fun q => q.code == w8 p.code))) := by
    intro p'
    cases h : (w8 p'.code == w8 p.code)
    · rfl
    · have h' : w8 p'.code = w8 p.code := by simpa using h
      simp only [coveredBy, Bool.true_and, h', bne_w8, show w8 43#u8 = 43 from rfl]
  simp only [e]
  cases hk : ((w8 p.code != 43 || V) && P.any (fun q => q.code == w8 p.code))
  · simp
  · rw [Bool.eq_iff_iff, List.any_eq_true]
    simp only [Bool.and_true, beq_iff_eq, iff_true]
    exact ⟨p, hp, rfl⟩

/-! ## The defaults and the broadcast address -/

section Spec

/-- The defaults `configured` keeps: fallback rows with no kept parameter
of the same code. They have code `k` exactly when no kept parameter has
it and a fallback row has it. -/
theorem defaults_any (ps fb : List DhcpEngineSpec.Parameter) (k : UInt8) :
    (fb.filter (fun p => !ps.any (fun q => q.code == p.code))).any (fun p => p.code == k) =
      (!ps.any (fun q => q.code == k) && fb.any (fun p => p.code == k)) := by
  rw [List.any_filter]
  cases hk : ps.any (fun q => q.code == k)
  · rw [Bool.not_false, Bool.true_and]
    congr 1
    funext p
    cases hp : (p.code == k)
    · simp
    · have : p.code = k := by simpa using hp
      simp [this, hk]
  · rw [Bool.not_true, Bool.false_and, List.any_eq_false]
    intro p _ e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨h1, rfl⟩ := e
    rw [hk] at h1
    cases h1

/-- With no kept parameter of code `k`, the first default of code `k` is
the first fallback row of code `k`. -/
theorem defaults_find (ps fb : List DhcpEngineSpec.Parameter) (k : UInt8)
    (hk : ps.any (fun q => q.code == k) = false) :
    (fb.filter (fun p => !ps.any (fun q => q.code == p.code))).find? (fun p => p.code == k) =
      fb.find? (fun p => p.code == k) := by
  rw [List.find?_filter]
  congr 1
  funext p
  cases hp : (p.code == k)
  · simp
  · have : p.code = k := by simpa using hp
    simp [this, hk]

/-- `broadcastDefault` on a list that is the kept parameters and the
defaults: the list, then the broadcast address `bc` when that is what
the list derives. -/
theorem broadcastDefault_eq (addr : Dhcp.IPv4) (l : List DhcpEngineSpec.Parameter)
    (bc : Option Dhcp.IPv4)
    (h : bc = if l.any (fun p => p.code == 28) then none else
      match l.find? (fun p => p.code == 1) with
      | some ⟨_, .addr mask⟩ => some (DhcpHostDefaults.broadcastAddress addr mask)
      | _ => none) :
    DhcpEngineSpec.broadcastDefault addr l =
      l ++ (bc.map fun b => (⟨28, .addr b⟩ : DhcpEngineSpec.Parameter)).toList := by
  unfold DhcpEngineSpec.broadcastDefault
  subst h
  split
  · simp
  · split <;> simp_all

/-- The address value of an optional parameter. -/
def addrOf : Option DhcpEngineSpec.Parameter → Option Dhcp.IPv4
  | some ⟨_, .addr x⟩ => some x
  | _ => none

theorem broadcast_addrOf (addr : Dhcp.IPv4) (o : Option DhcpEngineSpec.Parameter) :
    (match o with
      | some ⟨_, .addr mask⟩ => some (DhcpHostDefaults.broadcastAddress addr mask)
      | _ => none) = (addrOf o).map (DhcpHostDefaults.broadcastAddress addr) := by
  rcases o with _ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

/-- The subnet mask `broadcastDefault` finds in the kept parameters and
the defaults: the message's code-1 parameter when it has one, else the
first fallback row with code 1. -/
theorem configured_mask (P fb : List DhcpEngineSpec.Parameter) (V : Bool) :
    addrOf ((P.filter (kept V) ++ fb.filter (fun p => !(P.filter (kept V)).any
        (fun q => q.code == p.code))).find? (fun p => p.code == 1)) =
      match P.find? (fun p => p.code == 1) with
      | some ⟨_, .addr x⟩ => some x
      | some _ => none
      | none => fallbackMask fb := by
  have hps : (P.filter (kept V)).find? (fun p => p.code == 1) = P.find? (fun p => p.code == 1) := by
    rw [List.find?_filter]
    congr 1
    funext p
    cases hp : (p.code == 1)
    · simp
    · simp only
      cases hq : kept V p
      · have h1 : p.code = 1 := by simpa using hp
        have hc1 : DhcpEngineSpec.configurationCode 1 = true := by decide
        simp [kept, h1, hc1] at hq
      · rfl
  rw [List.find?_append, hps]
  cases hf : P.find? (fun p => p.code == 1) with
  | some q => rcases q with ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
  | none =>
    have hany : (P.filter (kept V)).any (fun q => q.code == 1) = false := by
      exact List.any_eq_false.mpr fun x hx => by
        have := List.find?_eq_none.mp (hps.trans hf) x hx
        simpa using this
    rw [Option.none_or, defaults_find _ _ _ hany, fallbackMask]
    rcases fb.find? (fun p => p.code == 1) with
      _ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

end Spec

/-! ## `configure` -/

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8}

/-- A new scratch buffer of the same length keeps what the constructor fixed. -/
theorem Fixed.withScratch {c : DhcpEngineSpec.ClientConfig} {s : Client B OFFERS OUT}
    (h : Fixed c s) (sc : alloc.vec.Vec U8) (hl : sc.val.length = s.scratch.val.length) :
    Fixed c { s with scratch := sc } :=
  ⟨h.config, h.fallback, h.filtered, by rw [hl]; exact h.scratch, h.fallbackBroadcast,
    h.fallbackMask, h.collect⟩

/-- The spec reading of a configuration built from `m`: the kept
parameters, the fallback rows whose codes are not covered, and the
broadcast address. With the vendor test and the covered codes of `m`,
and a broadcast address that is the one `broadcastDefault` derives, it is
`configured`. -/
theorem configuration_of_parts {c : DhcpEngineSpec.ClientConfig} {s : Client B OFFERS OUT}
    (hfx : Fixed c s) (m r : Received B) (hd : Decoded bytes m)
    (hrm : msgOf bytes r = msgOf bytes m)
    (address : U32) (cov : Codes)
    (hcov : ∀ y, has cov y = s.fallback.val.any (fun p => w8 p.code == y && coveredBy
      (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m))
      (vendorKnown c (msgOf bytes m)) p))
    (bc : Option U32)
    (hbc : bc.map w32 =
      let ps := (msgOf bytes m).parameters.filter (kept (vendorKnown c (msgOf bytes m)))
      let l := ps ++ c.fallback.filter (fun p => !ps.any (fun q => q.code == p.code))
      if l.any (fun p => p.code == 28) then none else
      match l.find? (fun p => p.code == 1) with
      | some ⟨_, .addr mask⟩ => some (DhcpHostDefaults.broadcastAddress (w32 address) mask)
      | _ => none) :
    configuration (msgOf bytes) c.fallback
        { address, source := some r, vendor := vendorKnown c (msgOf bytes m), covered := cov,
          broadcast := bc } =
      DhcpEngineSpec.configured c { msgOf bytes m with yiaddr := w32 address } := by
  have hP := msgOf_parameters hd
  have hcode : ∀ q ∈ (msgOf bytes m).parameters, DhcpEngineSpec.configurationCode q.code = true :=
    fun q hq => parametersOfWire_code (hP ▸ hq)
  -- The covered fallback rows are the ones a kept parameter covers.
  have hD : c.fallback.filter (fun p => !has cov p.code) =
      c.fallback.filter (fun p => !((msgOf bytes m).parameters.filter
        (kept (vendorKnown c (msgOf bytes m)))).any (fun q => q.code == p.code)) := by
    apply List.filter_congr
    intro p hp
    rw [hfx.fallback, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    have hcov' : ∀ y, has cov y = s.fallback.val.any (fun p => w8 p.code == y && coveredBy
        (msgOf bytes m).parameters (vendorKnown c (msgOf bytes m)) p) := by
      rw [hP]; exact hcov
    rw [show (parameter p').code = w8 p'.code from rfl, has_covered hcov' hcode hp']
  have hb := broadcastDefault_eq (w32 address) _ (bc.map w32) hbc
  unfold configuration DhcpEngineSpec.configured
  simp only [hrm, hD]
  congr 1
  erw [hb]
  cases bc <;> simp

/-- `configure`: the configuration it returns for message `m` and address
`address` is `configured c` of `m` with that address. Only the scratch
buffer changes, and it keeps its length. -/
theorem configure_spec {c : DhcpEngineSpec.ClientConfig} (hb : AsBytes inst bytes)
    (hf : Faithful cl (msgOf bytes)) (s : Client B OFFERS OUT) (hfx : Fixed c s)
    (m : Received B) (hd : Decoded bytes m) (hr : Reads s bytes m) (address : U32) :
    ∃ k sc, Client.configure inst cl s m address = ok (k, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧
      configuration (msgOf bytes) c.fallback k =
        DhcpEngineSpec.configured c { msgOf bytes m with yiaddr := w32 address } := by
  have hP := msgOf_parameters hd
  have hcode : ∀ q ∈ (msgOf bytes m).parameters, DhcpEngineSpec.configurationCode q.code = true :=
    fun q hq => parametersOfWire_code (hP ▸ hq)
  obtain ⟨sc1, hv1, hl1⟩ := vendor_recognized_spec (cl := cl) hb s hfx m hd hr
  have hsc := hfx.scratch
  obtain ⟨cov, sc2, hc2, hl2, hcov⟩ := covered_codes_spec hb (alloc.vec.Vec.deref s.fallback)
    s.index sc1.slice m (vendorKnown c (msgOf bytes m)) hr.long
    (by have := hr.room; have : sc1.slice.val.length = sc1.val.length := rfl; omega)
    (by have : sc1.slice.val.length = sc1.val.length := rfl; omega) hr.index
  have hcov' : ∀ y, has cov y = s.fallback.val.any (fun p => w8 p.code == y && coveredBy
      (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m))
      (vendorKnown c (msgOf bytes m)) p) := by
    intro y; rw [hcov y]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hl2' : (({ slice := sc2 } : alloc.vec.Vec U8)).val.length = s.scratch.val.length := by
    have : sc1.slice.val.length = sc1.val.length := rfl
    show sc2.val.length = _
    omega
  have hfx2 : Fixed c { s with scratch := { slice := sc2 } } := hfx.withScratch _ hl2'
  have hr2 : Reads { s with scratch := { slice := sc2 } } bytes m := hr.scratch _ hl2'
  obtain ⟨sc3, hp3, hl3⟩ := client_parameter_spec (cl := cl) hb _ hfx2.scratch m 28#u8 hr2
  obtain ⟨b', hcl, hbm⟩ := hf m
  have hclone : Received.Insts.CoreCloneClone.clone cl m = ok ⟨b', m.reading⟩ := by
    simp [Received.Insts.CoreCloneClone.clone, hcl,
      fictionet_proto_dhcp.dhcp.Message.Insts.CoreCloneClone.clone]
  have hparts := configuration_of_parts (address := address) hfx m ⟨b', m.reading⟩ hd hbm cov hcov'
  -- The broadcast test of `broadcastDefault`, on the kept parameters and the defaults.
  set V := vendorKnown c (msgOf bytes m) with hV
  set ps := (msgOf bytes m).parameters.filter (kept V) with hps
  have h28 : (ps ++ c.fallback.filter (fun p => !ps.any (fun q => q.code == p.code))).any
      (fun p => p.code == 28) =
      ((DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
        (fun p => p.code == w8 28#u8) || s.fallback_broadcast) := by
    rw [List.any_append, defaults_any, hps, kept_any V hcode, hfx.fallbackBroadcast, hP,
      show w8 28#u8 = (28 : UInt8) from rfl]
    cases (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
      (fun p => p.code == 28) <;> rfl
  cases hb28 : (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
      (fun p => p.code == w8 28#u8)
  · cases hfb : s.fallback_broadcast
    · have hl3' : sc3.val.length = s.scratch.val.length := by rw [hl3, hl2']
      obtain ⟨o, sc4, hm4, hl4, ho⟩ := mask_spec (cl := cl) hb { s with scratch := sc3 }
        (hfx.withScratch sc3 hl3') m hd (hr.scratch sc3 hl3')
      have hfind := (broadcast_addrOf (w32 address) _).trans
        (congrArg (Option.map (DhcpHostDefaults.broadcastAddress (w32 address)))
          ((configured_mask _ c.fallback V).trans ho.symm))
      have hno : ((ps ++ c.fallback.filter (fun p => !ps.any (fun q => q.code == p.code))).any
          (fun p => p.code == 28)) = false := by rw [h28, hb28, hfb]; rfl
      cases o with
      | none =>
        refine ⟨_, sc4, ?_, by rw [hl4, hl3'], hparts none ?_⟩
        · unfold Client.configure
          simp [lift, alloc.vec.Vec.deref_mut, hv1, hc2, hp3, hb28, hclone]
          simp only [hfb] at hm4
          simp [hfb, hm4]
        · dsimp only
          rw [hno]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hfind]
          rfl
      | some mk =>
        refine ⟨_, sc4, ?_, by rw [hl4, hl3'], hparts (some (address ||| ~~~mk)) ?_⟩
        · unfold Client.configure
          simp [lift, alloc.vec.Vec.deref_mut, hv1, hc2, hp3, hb28, hclone]
          simp only [hfb] at hm4
          simp [hfb, hm4]
        · dsimp only
          rw [hno]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hfind]
          simp [w32_broadcast_of]
    · refine ⟨_, sc3, ?_, by rw [hl3, hl2'], hparts none (by simp [h28, hb28, hfb])⟩
      unfold Client.configure
      simp [lift, alloc.vec.Vec.deref_mut, hv1, hc2, hp3, hb28, hclone]
      simp [hfb]
  · refine ⟨_, sc3, ?_, by rw [hl3, hl2'], hparts none (by simp [h28, hb28])⟩
    unfold Client.configure
    simp [lift, alloc.vec.Vec.deref_mut, hv1, hc2, hp3, hb28, hclone]

end Client

end DhcpClient

#print axioms DhcpClient.configuration_of_parts
#print axioms DhcpClient.configure_spec
