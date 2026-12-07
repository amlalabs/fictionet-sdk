import LinkNdAddressFacts
import LinkNdHeaderFacts

/-! # What the ND parser decides, in the RFC spec's terms

`ndModel` reads an ICMPv6 message the way `ndp::Message` does, check by
check, but over the RFC spec's octets and values: the hop limit, the type,
the length of the fixed part, the Code, the address and receiver checks of
RFC 4861 sections 6.1, 7.1 and 8.1, each option in order (`optModel`), and
the checksum. It gives the fixed part and the options the parser delivers,
or `none` where the parser refuses.

`LinkNdReceive` proves the translated parser decides `ndModel`. This file
proves what `ndModel` means against `LinkWireSpec`: what it accepts is a
valid message (`Link.Nd.Valid`) with no unusable option, delivered as
`Link.Nd.Receives` allows (`model_some`), and what it refuses is either
invalid or has an unusable option (`model_complete`). -/

namespace LinkNdModel

open Link Link.Nd

/-- A Source Link-Layer Address option a Router or Neighbor Solicitation
from the unspecified address must not carry (sections 6.1.1, 7.1.1). -/
def slla (k : Kind) (src : Ip6) (t : Nat) : Bool :=
  t == optSourceLinkAddr && isUnspecified src &&
    (k == .routerSolicitation || k == .neighborSolicitation)

/-- The options a message of kind `k` from `src` delivers, read in order:
`none` at the first option the parser refuses (a forbidden source
link-layer option, Length zero, an option the area cuts, or a used option
whose format is unusable), else the used options a receiver must act on. -/
def optModel (rx : Receiver) (k : Kind) (src : Ip6) (b : Bytes) : Option (List Option') :=
  match b with
  | [] => some []
  | [_] => none
  | t :: l :: rest =>
    if slla k src t.toNat then none
    else if l.toNat = 0 then none
    else if 8 * l.toNat - 2 > rest.length then none
    else
      if (k.usesWithNonce true).contains t.toNat &&
          unusableOnEthernet (interpret ⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩) then none
      else match optModel rx k src (rest.drop (8 * l.toNat - 2)) with
        | none => none
        | some tail => some
            (if (k.usesWithNonce true).contains t.toNat &&
                !mustIgnoreConfigured rx (interpret ⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩)
              then interpret ⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩ :: tail
              else tail)
termination_by b.length
decreasing_by simp; omega

open Classical in
/-- The message the parser delivers, or `none` where it refuses. -/
noncomputable def ndModel (rx : Receiver) (ip : IpFields) (b : Bytes) :
    Option (Body × List Option') :=
  if ip.hopLimit ≠ 255 then none else
  match kindOf (byteAt b 0) with
  | none => none
  | some k =>
    if b.length < k.fixedLen then none
    else if byteAt b 1 ≠ 0 then none
    else if LinkNdHeaderFacts.allowed rx ip.src (bodyOf k b) = false then none
    else if ¬ LinkNdAddressFacts.AddressValid (bodyOf k b) ip.src ip.dst then none
    else match optModel rx k ip.src (b.drop k.fixedLen) with
      | none => none
      | some os => if checksumValid ip b then some (bodyOf k b, os) else none

/-! ## Options -/

/-- An option's meaning has the option's type. -/
theorem interpret_type (o : RawOption) : (interpret o).type = o.type := by
  simp only [interpret]
  split_ifs <;> simp_all [Option'.type, optSourceLinkAddr, optTargetLinkAddr, optPrefixInfo,
    optRedirectedHeader, optMtu]

/-- What an option list's scan must show for `optModel` to accept it. -/
def Usable (k : Kind) (src : Ip6) (raws : List RawOption) : Prop :=
  ∀ o ∈ raws, slla k src o.type = false ∧
    ((k.usesWithNonce true).contains o.type = true → unusableOnEthernet (interpret o) = false)

/-- The options `optModel` delivers from the scanned options. -/
def delivered (rx : Receiver) (k : Kind) (raws : List RawOption) : List Option' :=
  (raws.filter fun o => (k.usesWithNonce true).contains o.type && !mustIgnoreConfigured rx (interpret o)).map interpret

theorem usable_cons (k : Kind) (src : Ip6) (o : RawOption)
    (raws : List RawOption) :
    Usable k src (o :: raws) ↔
      (slla k src o.type = false ∧
        ((k.usesWithNonce true).contains o.type = true → unusableOnEthernet (interpret o) = false)) ∧
      Usable k src raws := by
  simp [Usable]

/-- What `optModel` accepts is the spec's scan of the option area (section
4.6) with no framing error, every option usable, and it delivers the used
options a receiver must act on. -/
theorem optModel_some (rx : Receiver) (k : Kind) (src : Ip6) (b : Bytes) (os : List Option')
    (h : optModel rx k src b = some os) :
    ∃ raws, scanOptions b = (raws, none) ∧ Usable k src raws ∧ os = delivered rx k raws := by
  induction b using (measure List.length).wf.induction generalizing os with
  | h b ih =>
  rw [optModel.eq_def] at h
  match b with
  | [] =>
    simp only [Option.some.injEq] at h
    exact ⟨[], by simp [scanOptions_eq], by simp [Usable], by simp [← h, delivered]⟩
  | [_] => simp at h
  | t :: l :: rest =>
    have hlt : (rest.drop (8 * l.toNat - 2)).length < (t :: l :: rest).length := by simp; omega
    simp only at h
    by_cases hs : slla k src t.toNat = true
    · simp [hs] at h
    by_cases hz : l.toNat = 0
    · simp [hs, hz] at h
    by_cases hshort : 8 * l.toNat - 2 > rest.length
    · simp [hs, hz, hshort] at h
    by_cases hu : ((k.usesWithNonce true).contains t.toNat &&
        unusableOnEthernet (interpret ⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩)) = true
    · simp only [hs, hz, hshort, hu, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    rcases hres : optModel rx k src (rest.drop (8 * l.toNat - 2)) with _ | tail
    · simp only [hs, hz, hshort, hu, hres, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    obtain ⟨raws, hsc, husable, htl⟩ := ih _ hlt tail hres
    simp only [hs, hz, hshort, hu, hres, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    refine ⟨⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩ :: raws, ?_, ?_, ?_⟩
    · rw [scanOptions_eq]
      simp only [hz, ↓reduceIte, hshort, hsc]
    · refine (usable_cons k src _ raws).mpr ⟨⟨by simpa using hs, fun hc => ?_⟩, husable⟩
      simp only at hc
      simp only [hc, Bool.true_and] at hu
      simpa using hu
    · rw [← h, htl]
      simp only [delivered, List.filter_cons]
      split <;> simp_all

/-- `optModel` accepts every option area the spec's scan reads with no
framing error and whose options are usable. -/
theorem optModel_of_scan (rx : Receiver) (k : Kind) (src : Ip6) (b : Bytes)
    (raws : List RawOption) (hsc : scanOptions b = (raws, none)) (husable : Usable k src raws) :
    optModel rx k src b = some (delivered rx k raws) := by
  induction b using (measure List.length).wf.induction generalizing raws with
  | h b ih =>
  rw [optModel.eq_def]
  rw [scanOptions_eq] at hsc
  match b with
  | [] =>
    simp only [Prod.mk.injEq] at hsc
    simp [← hsc.1, delivered]
  | [_] => simp at hsc
  | t :: l :: rest =>
    have hlt : (rest.drop (8 * l.toNat - 2)).length < (t :: l :: rest).length := by simp; omega
    simp only at hsc ⊢
    by_cases hz : l.toNat = 0
    · simp [hz] at hsc
    by_cases hshort : 8 * l.toNat - 2 > rest.length
    · simp [hz, hshort] at hsc
    simp only [hz, hshort, ↓reduceIte, Prod.mk.injEq] at hsc
    obtain ⟨hraws, herr⟩ := hsc
    rw [← hraws] at husable
    obtain ⟨⟨hs, hu⟩, hrest⟩ := (usable_cons k src _ _).mp husable
    have hs' : slla k src t.toNat = false := hs
    have hnext := ih _ hlt _ (Prod.ext rfl herr) hrest
    have hu' : ((k.usesWithNonce true).contains t.toNat &&
        unusableOnEthernet (interpret ⟨t.toNat, l.toNat, rest.take (8 * l.toNat - 2)⟩)) = false := by
      cases hc : (k.usesWithNonce true).contains t.toNat
      · rfl
      · simpa using hu hc
    simp only [hs', hz, hshort, hu', Bool.false_eq_true, ↓reduceIte, hnext, ← hraws, delivered,
      List.filter_cons]
    split <;> simp_all

/-! ## The checks a valid message passes -/

theorem bodyOf_kind (k : Kind) (b : Bytes) : (bodyOf k b).kind = k := by
  cases k <;> rfl

/-- Outside a Redirect, a receiver's role does not change the common checks. -/
theorem commonBroken_redirect_free (k : Kind) (ip : IpFields) (b : Bytes) (hk : k ≠ .redirect)
    (c : Bool) : commonBroken k ip b c = commonBroken k ip b true := by
  cases k
  all_goals first | rfl | exact absurd rfl hk

theorem hasOption_false (os : List RawOption) (t : Nat) :
    hasOption os t = false ↔ ∀ o ∈ os, o.type ≠ t := by
  simp [hasOption]

/-- The facts of `commonBroken` a message that breaks none of its rules has. -/
theorem commonBroken_nil (k : Kind) (ip : IpFields) (b : Bytes) (hfull : k.fixedLen ≤ b.length)
    (h : commonBroken k ip b = []) :
    ip.hopLimit = 255 ∧ checksumValid ip b = true ∧ byteAt b 1 = 0 ∧
      (scanOptions (b.drop k.fixedLen)).2 = none ∧
      (∀ o ∈ (scanOptions (b.drop k.fixedLen)).1, slla k ip.src o.type = false) := by
  have notShort : ¬ b.length < k.fixedLen := by omega
  rcases hsc : scanOptions (b.drop k.fixedLen) with ⟨raws, err⟩
  unfold commonBroken at h
  simp only [notShort, decide_false, ↓reduceIte, hsc, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨hhop, hsum⟩, hcode⟩, -⟩, herr⟩, hspec⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [brokenIf] at hhop
    split at hhop <;> simp_all
  · simp only [brokenIf] at hsum
    split at hsum <;> simp_all
  · simp only [brokenIf] at hcode
    split at hcode <;> simp_all
  · cases err with
    | none => rfl
    | some e => cases e <;> simp at herr
  · intro o ho
    cases hu : isUnspecified ip.src
    · simp [slla, hu]
    · cases k with
      | routerSolicitation =>
        simp only [bodyOf, brokenIf, hu, Bool.true_and] at hspec
        have hn : hasOption raws optSourceLinkAddr = false := by
          revert hspec; cases hasOption raws optSourceLinkAddr <;> simp
        have := (hasOption_false raws _).mp hn o ho
        simp [slla, this]
      | neighborSolicitation =>
        simp only [bodyOf, brokenIf, hu, Bool.true_and, List.append_eq_nil_iff] at hspec
        have hn : hasOption raws optSourceLinkAddr = false := by
          revert hspec; cases hasOption raws optSourceLinkAddr <;> simp
        have := (hasOption_false raws _).mp hn o ho
        simp [slla, this]
      | routerAdvertisement => simp [slla]
      | neighborAdvertisement => simp [slla]
      | redirect => simp [slla]

/-- A Solicitation from the unspecified address whose options are usable
carries no Source Link-Layer Address option. -/
theorem no_slla (k : Kind) (src : Ip6) (raws : List RawOption) (hus : Usable k src raws)
    (hu : isUnspecified src = true) (hk : k = .routerSolicitation ∨ k = .neighborSolicitation) :
    hasOption raws optSourceLinkAddr = false := by
  apply (hasOption_false raws _).mpr
  intro o ho ht
  have := (hus o ho).1
  rcases hk with rfl | rfl <;> simp [slla, ht, hu] at this

/-- The common checks pass on a message with the facts `ndModel` checks. -/
theorem commonBroken_of (k : Kind) (ip : IpFields) (b : Bytes) (c : Bool)
    (raws : List RawOption) (hfull : k.fixedLen ≤ b.length) (hhop : ip.hopLimit = 255)
    (hsum : checksumValid ip b = true) (hcode : byteAt b 1 = 0)
    (hsc : scanOptions (b.drop k.fixedLen) = (raws, none)) (hus : Usable k ip.src raws)
    (haddr : LinkNdAddressFacts.AddressValid (bodyOf k b) ip.src ip.dst) :
    commonBroken k ip b c = [] := by
  have notShort : ¬ b.length < k.fixedLen := by omega
  have hslla := no_slla k ip.src raws hus
  unfold commonBroken
  simp only [notShort, decide_false, ↓reduceIte, hsc, brokenIf, hhop, hsum, hcode, bne_self_eq_false,
    Bool.not_true, Bool.false_eq_true, List.nil_append]
  cases k with
  | routerSolicitation =>
    simp only [bodyOf]
    cases hu : isUnspecified ip.src
    · simp
    · simp [hslla hu (Or.inl rfl)]
  | routerAdvertisement =>
    simp only [bodyOf, LinkNdAddressFacts.AddressValid] at haddr ⊢
    simp [haddr]
  | neighborSolicitation =>
    simp only [bodyOf, LinkNdAddressFacts.AddressValid] at haddr ⊢
    obtain ⟨hm, hsn⟩ := haddr
    cases hu : isUnspecified ip.src
    · simp [hm]
    · simp [hm, hsn hu, hslla hu (Or.inr rfl)]
  | neighborAdvertisement =>
    simp only [bodyOf, LinkNdAddressFacts.AddressValid] at haddr ⊢
    obtain ⟨hm, hsol⟩ := haddr
    cases hs : (byteAt b 4 / 64 % 2 == 1)
    · simp [hm]
    · simp [hm, hsol hs]
  | redirect =>
    simp only [bodyOf, LinkNdAddressFacts.AddressValid] at haddr ⊢
    obtain ⟨hl, hm, ht⟩ := haddr
    cases c
    · simp
    · rcases ht with ht | ht <;> simp [hl, hm, ht]

/-- What `ndModel` checks, when it accepts. -/
theorem ndModel_some (rx : Receiver) (ip : IpFields) (b : Bytes) (body : Body)
    (os : List Option') (h : ndModel rx ip b = some (body, os)) :
    ∃ k raws, kindOf (byteAt b 0) = some k ∧ ip.hopLimit = 255 ∧ k.fixedLen ≤ b.length ∧
      byteAt b 1 = 0 ∧ LinkNdHeaderFacts.allowed rx ip.src (bodyOf k b) = true ∧
      LinkNdAddressFacts.AddressValid (bodyOf k b) ip.src ip.dst ∧
      scanOptions (b.drop k.fixedLen) = (raws, none) ∧ Usable k ip.src raws ∧
      checksumValid ip b = true ∧ body = bodyOf k b ∧ os = delivered rx k raws := by
  unfold ndModel at h
  by_cases hhop : ip.hopLimit = 255
  swap
  · simp [hhop] at h
  simp only [hhop, ne_eq, not_true_eq_false, ↓reduceIte] at h
  rcases hk : kindOf (byteAt b 0) with _ | k
  · simp [hk] at h
  simp only [hk] at h
  by_cases hshort : b.length < k.fixedLen
  · simp [hshort] at h
  by_cases hcode : byteAt b 1 = 0
  swap
  · simp [hshort, hcode] at h
  by_cases hallow : LinkNdHeaderFacts.allowed rx ip.src (bodyOf k b) = true
  swap
  · simp [hshort, hcode, hallow] at h
  by_cases haddr : LinkNdAddressFacts.AddressValid (bodyOf k b) ip.src ip.dst
  swap
  · simp [hshort, hcode, hallow, haddr] at h
  simp only [hshort, hcode, hallow, haddr, ↓reduceIte, not_true_eq_false,
    Bool.true_eq_false] at h
  rcases hopt : optModel rx k ip.src (b.drop k.fixedLen) with _ | os'
  · simp [hopt] at h
  simp only [hopt] at h
  by_cases hsum : checksumValid ip b = true
  swap
  · simp [hsum] at h
  simp only [hsum, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨raws, hsc, hus, hd⟩ := optModel_some rx k ip.src _ os' hopt
  exact ⟨k, raws, rfl, hhop, by omega, hcode, hallow, haddr, hsc, hus, hsum, h.1.symm,
    by rw [← h.2, hd]⟩

/-- Option type 14 (`optNonce`) is always `.unrecognized`, which is never
unusable on Ethernet; thus `unusableOnEthernet` agrees on `usedOptionsWithNonce true`
and canonical `usedOptions`. -/
theorem unusable_withNonce_eq (k : Kind) (o : RawOption) :
    ((k.usesWithNonce true).contains o.type = true → unusableOnEthernet (interpret o) = false) ↔
    (k.uses.contains o.type = true → unusableOnEthernet (interpret o) = false) := by
  constructor
  · intro h hc
    apply h
    cases k <;> simp [Kind.usesWithNonce, Kind.uses] at hc ⊢ <;> first | exact hc | exact Or.inl hc
  · intro h hc
    by_cases h14 : o.type = optNonce
    · simp [interpret, h14, optNonce, optSourceLinkAddr, optTargetLinkAddr, optPrefixInfo,
        optRedirectedHeader, optMtu, unusableOnEthernet]
    · apply h
      cases k <;> simp [Kind.usesWithNonce, Kind.uses, h14] at hc ⊢ <;> exact hc

theorem usedOptionsWithNonce_any_unusable (m : Message)
    (hinter : ∀ o ∈ m.options, o.type = optNonce → unusableOnEthernet o = false) :
    (usedOptionsWithNonce true m).any unusableOnEthernet =
      (usedOptions m).any unusableOnEthernet := by
  apply Bool.eq_iff_iff.mpr
  simp only [usedOptionsWithNonce, usedOptions, List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨o, ⟨hm, huse⟩, hun⟩
    by_cases h14 : o.type = optNonce
    · exact absurd hun (by rw [hinter o hm h14]; decide)
    · refine ⟨o, ⟨hm, ?_⟩, hun⟩
      cases hk : m.body.kind <;> simp [hk, Kind.usesWithNonce, Kind.uses, h14] at huse ⊢ <;> exact huse
  · rintro ⟨o, ⟨hm, huse⟩, hun⟩
    refine ⟨o, ⟨hm, ?_⟩, hun⟩
    cases hk : m.body.kind <;> simp [hk, Kind.usesWithNonce, Kind.uses] at huse ⊢ <;>
      first | exact huse | exact Or.inl huse

private theorem valid_nonce_usable {rx : Receiver} {ip : IpFields} {b : Bytes} {m : Message}
    (hm : Valid rx ip b m) :
    ∀ o ∈ m.options, o.type = optNonce → unusableOnEthernet o = false := by
  obtain ⟨-, k, -, -, -, hdec⟩ := hm
  unfold decodeFields at hdec
  split_ifs at hdec
  rcases hsc : scanOptions (b.drop k.fixedLen) with ⟨raws, err⟩
  cases err with
  | some _ => simp [parseOptions, hsc] at hdec
  | none =>
    simp only [parseOptions, hsc, Option.some.injEq] at hdec
    subst hdec
    intro o ho h14
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ho
    rw [interpret_type] at h14
    simp [interpret, h14, optNonce, optSourceLinkAddr, optTargetLinkAddr, optPrefixInfo,
      optRedirectedHeader, optMtu, unusableOnEthernet]

/-- Removing the enhanced DAD option gives the configured receiver's
ordinary ND observation. -/
theorem receive_without_nonce {rx : Receiver} {ip : IpFields} {b : Bytes} {out : Outcome}
    (h : ReceivesConfiguredFor true rx ip b out) :
    ReceivesConfigured rx ip b
      (match out with
      | .accept body os => .accept body (os.filter fun o => o.type != optNonce)
      | .discard => .discard
      | .routerRedirect => .routerRedirect) := by
  unfold ReceivesConfiguredFor at h ⊢
  refine ⟨h.1, ?_⟩
  by_cases redirect : rx.role = .router ∧ byteAt b 0 = Kind.redirect.type <;>
    simp only [redirect, ↓reduceIte] at h ⊢
  · rcases h.2 with rfl | ⟨clean, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨clean, rfl⟩
  · rcases h.2 with ⟨invalid, rfl⟩ | ⟨m, valid, outcome⟩
    · exact Or.inl ⟨invalid, rfl⟩
    · refine Or.inr ⟨m, valid, ?_⟩
      rcases outcome with ⟨ign, ignore, rfl⟩ | ⟨bad, rfl⟩
      · left
        refine ⟨ign, ignore, congrArg (Outcome.accept m.body) ?_⟩
        simp only [usedOptionsWithNonce, List.filter_filter]
        apply List.filter_congr
        intro o _
        by_cases nonce : o.type = optNonce
        · cases m.body.kind <;>
            simp [Kind.usesWithNonce, Kind.uses, nonce, optNonce, optSourceLinkAddr,
              optTargetLinkAddr, optPrefixInfo, optRedirectedHeader, optMtu]
        · have hne : (o.type != optNonce) = true := bne_iff_ne.mpr nonce
          cases m.body.kind <;>
            simp [Kind.usesWithNonce, Kind.uses, hne, nonce]
      · right
        have same : usedOptionsWithNonce false m = usedOptions m := by
          cases h : m.body.kind <;> simp [usedOptionsWithNonce, usedOptions, h, Kind.usesWithNonce, Kind.uses]
        rw [usedOptionsWithNonce_any_unusable m (valid_nonce_usable valid)] at bad
        exact ⟨same.symm ▸ bad, rfl⟩

/-- The used options of a decoded message, filtered as `ReceivesConfiguredFor true`
filters them, are the ones `optModel` delivers, when every used option is
usable. -/
theorem delivered_eq (rx : Receiver) (k : Kind) (b : Bytes) (raws : List RawOption)
    (hus : ∀ o ∈ raws, (k.usesWithNonce true).contains o.type = true → unusableOnEthernet (interpret o) = false) :
    (usedOptionsWithNonce true ⟨bodyOf k b, raws.map interpret⟩).filter
      (fun o => !unusableOnEthernet o && !mustIgnoreConfigured rx o && !false) = delivered rx k raws := by
  simp only [usedOptionsWithNonce, bodyOf_kind, delivered, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro o ho
  simp only [Function.comp_apply, interpret_type, Bool.not_false, Bool.and_true]
  cases hc : (k.usesWithNonce true).contains o.type
  · simp
  · simp [hus o ho hc]

/-- What `ndModel` accepts is a valid message (`Link.Nd.Valid`), and
`Link.Nd.ReceivesConfiguredFor true` allows accepting it with the options `ndModel`
delivers. -/
theorem model_some_receives (rx : Receiver) (hwf : rx.WellFormed) (ip : IpFields) (b : Bytes)
    (body : Body) (os : List Option') (h : ndModel rx ip b = some (body, os)) :
    ReceivesConfiguredFor true rx ip b (.accept body os) := by
  obtain ⟨k, raws, hk, hhop, hfull, hcode, hallow, haddr, hsc, hus, hsum, hbody, hos⟩ :=
    ndModel_some rx ip b body os h
  have notShort : ¬ b.length < k.fixedLen := by omega
  have hrole : k = .redirect → rx.role = .host := by
    rintro rfl
    simp only [bodyOf, LinkNdHeaderFacts.allowed, Bool.and_eq_true, beq_iff_eq] at hallow
    exact hallow.1
  have hrs : k = .routerSolicitation → rx.role = .router := by
    rintro rfl
    simpa [bodyOf, LinkNdHeaderFacts.allowed] using hallow
  have h1 : ¬ (rx.role = .host ∧ k = .routerSolicitation) := by
    rintro ⟨hr, rfl⟩
    rw [hrs rfl] at hr
    cases hr
  have h2 : ¬ (rx.role = .router ∧ k = .redirect) := by
    rintro ⟨hr, rfl⟩
    rw [hrole rfl] at hr
    cases hr
  have hbroken : broken rx k ip b = [] := by
    unfold broken
    simp only [h1, h2, ↓reduceIte]
    rw [commonBroken_of k ip b _ raws hfull hhop hsum hcode hsc hus haddr]
    simp only [notShort, ↓reduceIte, List.nil_append]
    cases k with
    | redirect =>
      simp only [bodyOf, LinkNdHeaderFacts.allowed, Bool.and_eq_true, beq_iff_eq] at hallow ⊢
      simp [brokenIf, hallow.1, hallow.2]
    | neighborSolicitation =>
      simp only [bodyOf, LinkNdHeaderFacts.allowed] at hallow ⊢
      simp [brokenIf, hallow]
    | _ => rfl
  have hdec : decodeFields k b = some ⟨bodyOf k b, raws.map interpret⟩ := by
    simp [decodeFields, notShort, parseOptions, hsc]
  have hvalid : Valid rx ip b ⟨bodyOf k b, raws.map interpret⟩ :=
    ⟨hwf, k, hk, hbroken, hrole, hdec⟩
  have h3 : ¬ (rx.role = .router ∧ byteAt b 0 = Kind.redirect.type) := by
    rintro ⟨hr, h137⟩
    have : k = .redirect := by
      rw [h137] at hk
      simpa [kindOf, Kind.type] using hk.symm
    rw [hrole this] at hr
    cases hr
  refine ⟨hwf, ?_⟩
  simp only [h3, ↓reduceIte]
  refine Or.inr ⟨_, hvalid, Or.inl ⟨fun _ => false, fun _ h => by simp at h, ?_⟩⟩
  rw [hbody, hos, delivered_eq rx k b raws (fun o ho => (hus o ho).2)]

/-- A valid message whose used options are all usable is one `ndModel`
accepts. -/
theorem model_complete (rx : Receiver) (ip : IpFields) (b : Bytes) (m : Message)
    (hv : Valid rx ip b m) (hgood : (usedOptions m).any unusableOnEthernet = false) :
    ndModel rx ip b ≠ none := by
  obtain ⟨hwf, k, hk, hbroken, hredir, hdec⟩ := hv
  have hallow := LinkNdHeaderFacts.valid_allowed rx ip b m ⟨hwf, k, hk, hbroken, hredir, hdec⟩
  unfold decodeFields at hdec
  split_ifs at hdec with hshort
  rcases hsc : scanOptions (b.drop k.fixedLen) with ⟨raws, err⟩
  cases err with
  | some e => simp [parseOptions, hsc] at hdec
  | none =>
  simp only [parseOptions, hsc, Option.some.injEq] at hdec
  subst hdec
  have hfull : k.fixedLen ≤ b.length := by omega
  have hcommon : commonBroken k ip b = [] := by
    unfold broken at hbroken
    by_cases h1 : rx.role = .host ∧ k = .routerSolicitation
    · simp [h1] at hbroken
    by_cases h2 : rx.role = .router ∧ k = .redirect
    · have := hredir h2.2
      rw [h2.1] at this
      cases this
    simp only [h1, h2, ↓reduceIte, List.append_eq_nil_iff] at hbroken
    cases hr : rx.role with
    | host => simpa [hr] using hbroken.1
    | router =>
      have hk' : k ≠ .redirect := fun h => h2 ⟨hr, h⟩
      rw [← commonBroken_redirect_free k ip b hk' (rx.role == .host)]
      exact hbroken.1
  obtain ⟨hhop, hsum, hcode, -, hslla⟩ := commonBroken_nil k ip b hfull hcommon
  rw [hsc] at hslla
  have haddr := LinkNdAddressFacts.commonBroken_address_valid k ip b hfull hcommon
  have hus : Usable k ip.src raws := by
    intro o ho
    refine ⟨hslla o ho, (unusable_withNonce_eq k o).mpr fun hc => ?_⟩
    have hin : interpret o ∈ usedOptions ⟨bodyOf k b, raws.map interpret⟩ := by
      simp only [usedOptions, bodyOf_kind, List.mem_filter, List.mem_map, interpret_type]
      exact ⟨⟨o, ho, rfl⟩, hc⟩
    have := List.any_eq_false.mp hgood _ hin
    simpa using this
  unfold ndModel
  simp only [hhop, ne_eq, not_true_eq_false, ↓reduceIte, hk, hshort, hcode]
  simp only [show LinkNdHeaderFacts.allowed rx ip.src (bodyOf k b) = true from hallow,
    Bool.true_eq_false, ↓reduceIte, haddr, not_true_eq_false,
    optModel_of_scan rx k ip.src _ raws hsc hus, hsum]
  simp

/-- What `Link.Nd.ReceivesConfiguredFor true` allows for each verdict of `ndModel`:
accepting what it accepts, with the options it delivers, and discarding
what it refuses. -/
theorem model_receives (rx : Receiver) (hwf : rx.WellFormed) (ip : IpFields) (b : Bytes) :
    ReceivesConfiguredFor true rx ip b (match ndModel rx ip b with
      | some (body, os) => .accept body os
      | none => .discard) := by
  rcases h : ndModel rx ip b with _ | ⟨body, os⟩
  · refine ⟨hwf, ?_⟩
    split
    · exact Or.inl rfl
    · by_cases hv : ∃ m, Valid rx ip b m
      · obtain ⟨m, hm⟩ := hv
        refine Or.inr ⟨m, hm, Or.inr ⟨?_, rfl⟩⟩
        have hbad : (usedOptions m).any unusableOnEthernet = true := by
          by_contra hnb
          exact model_complete rx ip b m hm (by simpa using hnb) h
        rwa [usedOptionsWithNonce_any_unusable m (valid_nonce_usable hm)]
      · exact Or.inl ⟨hv, rfl⟩
  · exact model_some_receives rx hwf ip b body os h

/-- What `ndModel` refuses, of a message of an ND type that is not a
Redirect to a router: a message that breaks a rule (`Link.Nd.Rejects`), or
a valid one with an unusable used option. -/
theorem model_none_rejects (rx : Receiver) (hwf : rx.WellFormed) (ip : IpFields) (b : Bytes)
    (k : Kind) (hk : kindOf (byteAt b 0) = some k) (hnr : ¬ (rx.role = .router ∧ k = .redirect))
    (h : ndModel rx ip b = none) :
    (∃ e, Rejects rx ip b e) ∨
      ∃ m, Valid rx ip b m ∧ (usedOptions m).any unusableOnEthernet = true := by
  by_cases hb : broken rx k ip b = []
  · right
    rcases hd : decodeFields k b with _ | m
    · exfalso
      unfold decodeFields at hd
      unfold broken at hb
      by_cases h1 : rx.role = .host ∧ k = .routerSolicitation
      · simp [h1] at hb
      simp only [h1, hnr, ↓reduceIte, List.append_eq_nil_iff] at hb
      have hc := hb.1
      unfold commonBroken at hc
      split_ifs at hd with hshort
      · simp [hshort, brokenIf] at hc
      · rcases hsc : scanOptions (b.drop k.fixedLen) with ⟨raws, err⟩
        cases err with
        | none => simp [parseOptions, hsc] at hd
        | some e =>
          simp only [hshort, decide_false, ↓reduceIte, hsc, List.append_eq_nil_iff] at hc
          cases e <;> simp at hc
    · have hv : Valid rx ip b m := ⟨hwf, k, hk, hb, fun hr => by
        cases hrr : rx.role with
        | host => rfl
        | router => exact absurd ⟨hrr, hr⟩ hnr, hd⟩
      refine ⟨m, hv, ?_⟩
      by_contra hbad
      exact model_complete rx ip b m hv (by simpa using hbad) h
  · left
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hb
    exact ⟨e, hwf, k, hk, he⟩

end LinkNdModel
