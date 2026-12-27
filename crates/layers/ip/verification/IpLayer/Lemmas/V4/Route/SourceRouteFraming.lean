import Ipv4Options
import Ip.Spec.HostRules
import IpLayer.Lemmas.V4.Base.Taken

/-! The ingress option list and the decoder's framing find the same source routes. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole IpLayerHost

set_option autoImplicit false

namespace IpLayerV4

/-- Taking the complete first header preserves the option reading and its length. -/
theorem header4_source_route_allowed (p : Bytes) (wf : WellFormed4 p)
    (allowed : SourceRouteAllowed4 ipChoices p) :
    v4HeaderLen (header4 p) = (header4 p).length ∧
      SourceRouteAllowed4 ipChoices (header4 p) := by
  have positive : 0 < v4Ihl p * 4 := by have := wf.fields.ihl_ge_5; omega
  have same : v4Ihl (header4 p) = v4Ihl p := by
    unfold v4Ihl at ⊢
    unfold header4 byteAt
    rw [List.getElem?_take_of_lt positive]
  have size : (header4 p).length = v4HeaderLen p := by
    unfold header4
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.le_trans wf.fields.header_le_total wf.fields.total_le_len)
  refine ⟨by rw [size]; simp only [v4HeaderLen, same], ?_⟩
  have opts : options4 (header4 p) = options4 p := by
    unfold options4
    rw [same]
    have taken : header4 (header4 p) = header4 p := by
      change ((p.take (v4Ihl p * 4)).take (v4Ihl (header4 p) * 4)) = _
      rw [same, List.take_take, Nat.min_self]
      rfl
    rw [taken]
  unfold SourceRouteAllowed4 at allowed ⊢
  rw [opts]
  exact allowed

/-- Appending a payload to a complete IPv4 header leaves the option reading unchanged. -/
theorem options4_header_append (header body : Bytes) (nonempty : 0 < header.length)
    (length_eq : v4HeaderLen header = header.length) :
    options4 (header ++ body) = options4 header := by
  have same : v4Ihl (header ++ body) = v4Ihl header := by
    unfold v4Ihl byteAt
    rw [List.getElem?_append_left nonempty]
  unfold options4
  rw [same]
  have hdr : header4 (header ++ body) = header4 header := by
    unfold header4
    rw [same, show v4Ihl header * 4 = header.length from length_eq, List.take_left]
    simp
  rw [hdr]

def rawSourceRoute (item : Nat × RawOption) : Bool :=
  match item.snd with
  | .single _ => false
  | .tlv kind _ _ => decide (kind = 131 ∨ kind = 137)

private theorem optionList_sourceRoute_eq (position : Nat) (bytes : Bytes) (fuel : Nat)
    (enough : bytes.length ≤ fuel) (sound : (frameIpv4Options position bytes).error = none) :
    (optionList fuel bytes).any sourceRoute =
      (frameIpv4Options position bytes).items.any rawSourceRoute := by
  induction fuel generalizing position bytes with
  | zero =>
    have empty : bytes = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp enough)
    subst bytes
    rw [frameIpv4Options]
    rfl
  | succ fuel ih =>
    cases bytes with
    | nil =>
      rw [frameIpv4Options]
      rfl
    | cons kind rest =>
      by_cases stop : kind.toNat = 0
      · rw [Ipv4Options.frame0 _ _ _ stop]
        simp [optionList, stop, rawSourceRoute]
      · by_cases nop : kind.toNat = 1
        · rw [Ipv4Options.frame1 _ _ _ nop] at sound ⊢
          simp only [optionList, nop, ↓reduceIte, List.any_cons, rawSourceRoute, Bool.false_or]
          exact ih _ _ (by simpa using enough) sound
        · cases rest with
          | nil =>
            exact (Ipv4Options.frame_short _ _ stop nop sound).elim
          | cons length data =>
            have fits : ¬ (length.toNat < 2 ∨ length.toNat - 2 > data.length) :=
              fun overflow => Ipv4Options.frame_bad _ _ _ _ stop nop overflow sound
            rw [Ipv4Options.frame_tlv _ _ _ _ stop nop fits] at sound ⊢
            simp only [optionList, stop, nop, ↓reduceIte, List.any_cons, rawSourceRoute]
            have kindMatched :
                sourceRoute (kind :: length :: data.take (length.toNat - 2)) =
                  decide (kind.toNat = 131 ∨ kind.toNat = 137) := by
              rw [Bool.eq_iff_iff]
              simp [sourceRoute, byteAt, Bool.or_eq_true, decide_eq_true_eq]
            have restFits : (data.drop (length.toNat - 2)).length ≤ fuel := by
              simp only [List.length_cons] at enough
              simp only [List.length_drop]
              omega
            rw [kindMatched, ih _ _ restFits sound]

/-- Agreement of the two option readings for a validated IPv4 header. -/
theorem sourceRoute_framing_eq (packet : Bytes)
    (sound : (frameIpv4Options 20 (slice packet 20 (v4HeaderLen packet - 20))).error = none) :
    (options4 packet).any sourceRoute =
      (frameIpv4Options 20 (slice packet 20 (v4HeaderLen packet - 20))).items.any rawSourceRoute := by
  unfold options4 header4
  rw [List.drop_take]
  exact optionList_sourceRoute_eq _ _ _ (by
    simp only [List.length_take, List.length_drop]
    omega) sound

private theorem no_interpreted_source_route (items : List (Nat × RawOption))
    (options : List (Nat × Ipv4Option)) (read : interpretAll items = .ok options)
    (absent : items.any rawSourceRoute = false) :
    (options.map Prod.snd).find? Ipv4Option.isSourceRoute = none := by
  induction items generalizing options with
  | nil =>
    have empty : options = [] := by simpa [interpretAll] using read.symm
    subst options
    rfl
  | cons item rest ih =>
    obtain ⟨position, raw⟩ := item
    rw [List.any_cons, Bool.or_eq_false_iff] at absent
    obtain ⟨headAbsent, tailAbsent⟩ := absent
    unfold interpretAll at read
    simp only [Bind.bind, Except.bind] at read
    cases found : interpretIpv4Option position raw with
    | error _ => rw [found] at read; cases read
    | ok parsed =>
      rw [found] at read
      cases tail : interpretAll rest with
      | error _ => rw [tail] at read; cases read
      | ok decoded =>
        rw [tail] at read
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at read
        subst options
        have parsedEq : parsed = decodeIpv4Option raw := by
          unfold interpretIpv4Option at found
          split at found
          · exact (Except.ok.inj found).symm
          · cases found
        have notSourceRoute : parsed.isSourceRoute = false := by
          rw [parsedEq]
          cases raw with
          | single code => cases code <;> rfl
          | tlv kind length data =>
            have notRoute : ¬ (kind = 131 ∨ kind = 137) :=
              fun route => Bool.noConfusion ((decide_eq_true route).symm.trans headAbsent)
            unfold decodeIpv4Option
            dsimp only
            simp only [(not_or.mp notRoute).left, (not_or.mp notRoute).right, ↓reduceIte]
            split_ifs <;> rfl
        simp only [List.map_cons, List.find?_cons, notSourceRoute]
        exact ih decoded tail tailAbsent

/-- A decoded datagram with an allowed options list carries no interpreted source route. -/
theorem ipv4Meaning_no_source_route (packet : Bytes) (datagram : Ipv4Datagram)
    (clean : Clean4 packet)
    (meaning : ipv4Meaning packet = some datagram)
    (allowed : (options4 packet).any sourceRoute = false) :
    datagram.header.options.find? Ipv4Option.isSourceRoute = none := by
  have sound := ((options_fault_none_iff packet).mp clean).left
  rw [sourceRoute_framing_eq packet sound] at allowed
  let framed := frameIpv4Options 20 (slice packet 20 (v4HeaderLen packet - 20))
  change framed.items.any rawSourceRoute = false at allowed
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  · cases read : interpretAll framed.items with
    | error _ =>
      change interpretAll (frameIpv4Options 20 (slice packet 20 (v4HeaderLen packet - 20))).items = _ at read
      rw [read] at meaning
      cases meaning
    | ok options =>
      have absent := no_interpreted_source_route framed.items options read allowed
      change interpretAll (frameIpv4Options 20 (slice packet 20 (v4HeaderLen packet - 20))).items = _ at read
      rw [read] at meaning
      cases meaning
      exact absent
  · cases meaning

end IpLayerV4
