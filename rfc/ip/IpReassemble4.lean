import IpReceive4

/-!
# IPv4 reassembly that meets the protocol spec (RFC 791 3.2, RFC 1122 3.3.2, RFC 3168 5.3)

`build` reassembles a list of fragments the way RFC 791 3.2's procedure does:
the header of the fragment at offset zero with More Fragments and the offset
cleared and Total Length set from the total data length, which a fragment with
More Fragments clear gives ("IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)",
RFC 791 3.2); each data octet from a fragment that holds it; the ECN field by RFC 3168 5.3 (CE if
any fragment has CE, otherwise the offset-zero fragment's).

The main theorem, `build_reassembles`, is the RFC's promise that a complete
set of fragments can be reassembled: from `Ipv4FragmentsComplete` and the
other premises of `delivers_576`, `build` gives a datagram that meets
`Ipv4Reassembly`. With it:

* `timedReassembler_contract`: a reassembler with a fixed timeout of `T > 0`
  milliseconds (or seconds; any unit the arrival times use) meets
  `Ipv4TimedReassemblyContract`: it delivers every complete set that arrives
  before the deadline, discards everything when the deadline passes, and
  keeps only fragments it received.
* `fixedReassembler_contract`: the same reassembler meets
  `Ipv4ReassemblyContract`.
* `reassembler_delivers_example`: two fragments of one datagram, from octets
  the receiver accepts, are delivered as the whole datagram.
* `noDelivery_not_timed_contract`, `noDelivery_not_contract`: the reassembler
  that never delivers breaks both contracts.

The guard that decides delivery is classical: `Ipv4Reassembly` asks that each
fragment be the meaning of some received octets, which is a property of where
the fragments came from, not one a function of the fragments can compute.
What is delivered is computed by `build`.
-/

namespace FictionetSpec.Ip
namespace Witness

/-! ## The reassembled datagram -/

/-- Fragment `f` holds data octet `k` of the original datagram. -/
def holds (k : Nat) (f : Ipv4Datagram) : Bool := fragStart f ≤ k && k < fragEnd f

/-- RFC 791 3.2: "IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)". -/
def totalData (fs : List Ipv4Datagram) : Nat :=
  match fs.find? (fun f => !f.header.mf) with
  | some f => fragEnd f
  | none => 0

/-- RFC 791 3.2: "IF FO = 0 THEN put header in header buffer". -/
def firstOf (fs : List Ipv4Datagram) : Option Ipv4Datagram :=
  fs.find? (fun f => fragStart f == 0)

/-- RFC 3168 5.3: CE survives reassembly; otherwise the offset-zero
fragment's codepoint, which every fragment shares when they all agree. -/
def ecnOf (fs : List Ipv4Datagram) (first : Ipv4Datagram) : Nat :=
  if fs.any (fun f => f.header.tos.toNat % 4 == 3) then 3 else first.header.tos.toNat % 4

/-- Data octet `k`, from the first fragment that holds it. -/
def dataAt (fs : List Ipv4Datagram) (k : Nat) : UInt8 :=
  match fs.find? (holds k) with
  | some f => f.payload.getD (k - fragStart f) 0
  | none => 0

/-- The reassembled datagram, when a fragment at offset zero is present. -/
def build (fs : List Ipv4Datagram) : Option Ipv4Datagram :=
  match firstOf fs with
  | none => none
  | some first =>
    some
      { header :=
          { first.header with
            mf := false, fragmentOffset := 0,
            tos := BitVec.ofNat 8 (first.header.tos.toNat / 4 * 4 + ecnOf fs first),
            totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + totalData fs) }
        payload := (List.range (totalData fs)).map (dataAt fs) }

theorem ecnOf_lt (fs : List Ipv4Datagram) (first : Ipv4Datagram) : ecnOf fs first < 4 := by
  unfold ecnOf; split <;> omega

theorem tos_split (x : BitVec 8) (code : Nat) (small : code < 4) :
    (BitVec.ofNat 8 (x.toNat / 4 * 4 + code)).toNat % 4 = code ∧
    (BitVec.ofNat 8 (x.toNat / 4 * 4 + code)).toNat / 4 = x.toNat / 4 := by
  have hx := x.isLt
  have : x.toNat / 4 * 4 + code < 2 ^ 8 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

/-- A complete set of fragments is reassembled: the premises of
`Ipv4ReassemblyContract.delivers_576` give a datagram from `build` that meets
`Ipv4Reassembly`. -/
theorem build_reassembles (fs : List Ipv4Datagram) (tdl : Nat) (first : Ipv4Datagram)
    (complete : Ipv4FragmentsComplete fs tdl)
    (wire : ∀ f ∈ fs, ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f)
    (ecnOk : ¬ ((∃ f ∈ fs, f.header.tos.toNat % 4 = 0) ∧ (∃ f ∈ fs, f.header.tos.toNat % 4 = 3)))
    (firstIn : first ∈ fs) (start : fragStart first = 0)
    (small : first.header.ihl.toNat * 4 + tdl ≤ ipv4MinReassembly) :
    ∃ r, build fs = some r ∧ Ipv4Reassembly fs r := by
  obtain ⟨notWhole, same, -, ⟨l, lIn, lLast⟩, lastEnds, -, covered⟩ := complete
  -- the offset-zero fragment `build` uses
  obtain ⟨first', hfirst⟩ : ∃ f, firstOf fs = some f := by
    cases h : firstOf fs with
    | some f => exact ⟨f, rfl⟩
    | none =>
      exfalso
      have := List.find?_eq_none.mp h first firstIn
      simp [start] at this
  have first'In : first' ∈ fs := List.mem_of_find?_eq_some hfirst
  have first'Start : fragStart first' = 0 := by
    have := List.find?_some hfirst; simpa using this
  -- the total data length `build` uses is `tdl`
  have total : totalData fs = tdl := by
    unfold totalData
    cases h : fs.find? (fun f => !f.header.mf) with
    | none =>
      have := List.find?_eq_none.mp h l lIn
      simp [lLast] at this
    | some g =>
      have gIn := List.mem_of_find?_eq_some h
      have gLast := List.find?_some h
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at gLast
      exact lastEnds g gIn gLast
  have ihlBound : first'.header.ihl.toNat * 4 + tdl ≤ 65535 := by
    have := first'.header.ihl.isLt
    have := first.header.ihl.isLt
    unfold ipv4MinReassembly at small
    omega
  have code := ecnOf_lt fs first'
  obtain ⟨tosLow, tosHigh⟩ := tos_split first'.header.tos (ecnOf fs first') code
  simp only [build, hfirst, Option.some.injEq, exists_eq_left']
  refine ⟨fun f hf => ⟨notWhole f hf, wire f hf⟩, tdl, first', l, same, first'In, first'Start,
    lIn, lLast, lastEnds l lIn lLast, covered, ihlBound, ?_, ?_, ?_, ?_, ?_⟩
  · -- RFC 3168 5.3
    simp only [tosLow]
    refine ⟨code, ?_, ?_⟩
    · intro ce
      simp only [List.mem_map] at ce
      obtain ⟨g, gIn, gCe⟩ := ce
      refine ⟨?_, ?_⟩
      · intro zero
        simp only [List.mem_map] at zero
        obtain ⟨h, hIn, hZero⟩ := zero
        exact ecnOk ⟨⟨h, hIn, hZero⟩, ⟨g, gIn, gCe⟩⟩
      · unfold ecnOf
        rw [ite_eq_left_of_eq_true _ _ (eq_true (List.any_eq_true.mpr ⟨g, gIn, by simp [gCe]⟩))]
    · intro c cIn all
      have firstCode := all (first'.header.tos.toNat % 4)
        (List.mem_map.mpr ⟨first', first'In, rfl⟩)
      unfold ecnOf
      split
      · rename_i anyCe
        obtain ⟨g, gIn, gCe⟩ := List.any_eq_true.mp anyCe
        simp only [beq_iff_eq] at gCe
        rw [← all _ (List.mem_map.mpr ⟨g, gIn, rfl⟩), gCe]
      · exact firstCode
  · simp only [tosHigh]
  · simp only [total]
  · simp only [List.length_map, List.length_range, total]
  · intro k hk
    obtain ⟨g, gIn, gStart, gEnd⟩ := covered k hk
    cases h : fs.find? (holds k) with
    | none =>
      have := List.find?_eq_none.mp h g gIn
      simp [holds, gStart, gEnd] at this
    | some f =>
      have fIn := List.mem_of_find?_eq_some h
      have fHolds := List.find?_some h
      simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at fHolds
      refine ⟨f, fIn, fHolds.1, fHolds.2, ?_⟩
      have kIn : k - fragStart f < f.payload.length := by unfold fragEnd at fHolds; omega
      simp only [List.getElem?_map, List.getElem?_range (show k < totalData fs by omega),
        Option.map_some, dataAt, h, List.getElem?_eq_getElem kIn, List.getD_eq_getElem?_getD,
        Option.getD_some]

/-! ## The reassemblers -/

/-- A fixed timeout of `T` from the first arrival (RFC 1122 3.3.2: "The
reassembly timeout value SHOULD be a fixed value"). -/
def fixedDeadline (T : Nat) : List (Nat × Ipv4Datagram) → Nat
  | [] => T
  | (t, _) :: _ => t + T

open Classical in
/-- Deliver `build`'s datagram while the deadline has not passed, when it is a
correct reassembly of what is held. -/
noncomputable def timedReasm (T now : Nat) (fs : List (Nat × Ipv4Datagram)) :
    Option Ipv4Datagram :=
  if Ipv4DeadlineTrace (fixedDeadline T) fs ∧ (∀ a ∈ fs, a.1 ≤ now) ∧ now < fixedDeadline T fs ∧
      ∃ r, build (fs.map Prod.snd) = some r ∧ Ipv4Reassembly (fs.map Prod.snd) r
  then build (fs.map Prod.snd) else none

open Classical in
/-- Keep what was received until the deadline or until delivery. -/
noncomputable def timedRetained (T now : Nat) (fs : List (Nat × Ipv4Datagram)) :
    List (Nat × Ipv4Datagram) :=
  if now < fixedDeadline T fs ∧ timedReasm T now fs = none then fs else []

theorem timedReassembler_contract (T : Nat) (positive : 0 < T) :
    Ipv4TimedReassemblyContract (fixedDeadline T) (timedReasm T) (timedRetained T) where
  deadline_positive := fun t f => by simp [fixedDeadline]; omega
  deadline_update := by
    intro fs t f nonempty _ _ before
    cases fs with
    | nil => exact absurd rfl nonempty
    | cons a rest => simpa [fixedDeadline] using before
  sound := by
    intro now fs r h
    unfold timedReasm at h
    split at h
    · rename_i guard
      obtain ⟨trace, arrived, live, r', built, reassembly⟩ := guard
      rw [built] at h
      cases h
      exact ⟨trace, arrived, live, reassembly⟩
    · cases h
  expires := by
    intro now fs passed
    have notLive : ¬ now < fixedDeadline T fs := by omega
    refine ⟨?_, ?_⟩
    · unfold timedReasm; simp [notLive]
    · unfold timedRetained; simp [notLive]
  retains_received := by
    intro now fs f h
    unfold timedRetained at h
    split at h
    · exact h
    · cases h
  delivered := by
    intro now fs r h
    unfold timedRetained
    simp [h]
  delivers_576 := by
    intro now fs tdl first trace arrived live complete wire aligned ecnOk firstIn start small
    have ecnOk' : ¬ ((∃ f ∈ fs.map Prod.snd, f.header.tos.toNat % 4 = 0) ∧
        (∃ f ∈ fs.map Prod.snd, f.header.tos.toNat % 4 = 3)) := by
      rintro ⟨⟨f, fIn, f0⟩, ⟨g, gIn, g3⟩⟩
      apply ecnOk
      simp only [List.mem_map] at fIn gIn ⊢
      obtain ⟨a, aIn, rfl⟩ := fIn
      obtain ⟨c, cIn, rfl⟩ := gIn
      exact ⟨⟨a, aIn, f0⟩, ⟨c, cIn, g3⟩⟩
    obtain ⟨r, built, reassembly⟩ :=
      build_reassembles _ tdl first complete wire ecnOk' firstIn start small
    refine ⟨r, ?_⟩
    unfold timedReasm
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨trace, arrived, live, r, built, reassembly⟩), built]

open Classical in
/-- The reassembler of `Ipv4ReassemblyContract` with timeout `T`. -/
noncomputable def fixedReasm (T : Nat) (fs : List (Nat × Ipv4Datagram)) : Option Ipv4Datagram :=
  if Ipv4WithinTimeout T fs ∧
      ∃ r, build (fs.map Prod.snd) = some r ∧ Ipv4Reassembly (fs.map Prod.snd) r
  then build (fs.map Prod.snd) else none

theorem fixedReassembler_contract (T : Nat) (positive : 0 < T) :
    Ipv4ReassemblyContract T (fixedReasm T) where
  timeout_pos := positive
  sound := by
    intro fs r h
    unfold fixedReasm at h
    split at h
    · rename_i guard
      obtain ⟨within, r', built, reassembly⟩ := guard
      rw [built] at h
      cases h
      exact ⟨within, reassembly⟩
    · cases h
  delivers_576 := by
    intro fs tdl first complete wire aligned ecnOk within firstIn start small
    have ecnOk' : ¬ ((∃ f ∈ fs.map Prod.snd, f.header.tos.toNat % 4 = 0) ∧
        (∃ f ∈ fs.map Prod.snd, f.header.tos.toNat % 4 = 3)) := by
      rintro ⟨⟨f, fIn, f0⟩, ⟨g, gIn, g3⟩⟩
      apply ecnOk
      simp only [List.mem_map] at fIn gIn
      obtain ⟨a, aIn, rfl⟩ := fIn
      obtain ⟨c, cIn, rfl⟩ := gIn
      exact ⟨⟨a, aIn, f0⟩, ⟨c, cIn, g3⟩⟩
    obtain ⟨r, built, reassembly⟩ :=
      build_reassembles _ tdl first complete wire ecnOk' firstIn start small
    refine ⟨r, ?_⟩
    unfold fixedReasm
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨within, r, built, reassembly⟩), built]

/-! ## Two fragments delivered, and the reassembler that delivers nothing -/

/-- The checks of a datagram without options that breaks no rule. -/
def plainValid (b : Bytes) : Bool :=
  20 ≤ b.length && v4Version b == 4 && v4Ihl b == 5 &&
    Wire.onesSum (toWire (b.take 20)) == 65535 && 20 ≤ v4TotalLength b &&
    v4TotalLength b ≤ b.length && !v4ReservedFlag b &&
    !(v4MF b && (v4TotalLength b - 20) % 8 != 0)

theorem plainValid_valid {b : Bytes} (h : plainValid b = true) (s : Bool := false) :
    Ipv4Valid b s := by
  simp only [plainValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨len, ver⟩, ihl⟩, sum⟩, tl⟩, tlLen⟩, rsv⟩, frag⟩ := h
  have hl : v4HeaderLen b = 20 := by unfold v4HeaderLen; omega
  intro e he
  cases e with
  | truncated => rcases he with l | ⟨-, l⟩ | ⟨-, l⟩ <;> omega
  | badVersion => exact he.2 ver
  | badIhl => have := he.2; omega
  | badChecksum => exact he.2.2.2 (by rw [hl]; exact sum)
  | badTotalLength => have := he.2; omega
  | reservedFlag => rw [he.2] at rsv; cases rsv
  | fragmentMisaligned =>
    obtain ⟨-, -, mf, mis⟩ := he
    rcases frag with no | aligned
    · rw [mf] at no; cases no
    · rw [hl] at mis
      simp only [bne_eq_false_iff_eq] at aligned
      exact mis aligned
  | _ =>
    have area : slice b 20 (v4HeaderLen b - 20) = [] := by rw [hl]; simp [slice]
    exact optionsError_empty (area ▸ he.2)

/-- The datagram `b` means, when it has a meaning. -/
def meaningOf (b : Bytes) : Ipv4Datagram :=
  match ipv4Meaning b with
  | some d => d
  | none => ⟨⟨0, 0, 0, 0, false, false, false, 0, 0, 0, 0, 0, 0, []⟩, []⟩

theorem meaningOf_eq {b : Bytes} (h : (ipv4Meaning b).isSome = true) :
    ipv4Meaning b = some (meaningOf b) := by
  unfold meaningOf
  cases hm : ipv4Meaning b with
  | none => rw [hm] at h; cases h
  | some d => rfl

theorem wire_of_plainValid {b : Bytes} (h : plainValid b = true)
    (defined : (ipv4Meaning b).isSome = true) :
    ¬ Ipv4MustReject b ∧ ipv4Meaning b = some (meaningOf b) := by
  refine ⟨?_, meaningOf_eq defined⟩
  obtain ⟨d, hd⟩ := decode4_contract.accepts_valid b (plainValid_valid h)
  exact (decode4_accepts_iff b).mp ⟨d, hd⟩

/-- The first fragment of a 16-octet UDP datagram from 192.0.2.1 to
192.0.2.2 (Identification 7): offset 0, More Fragments set, octets 1 to 8. -/
def fragment1 : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 7, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    [1, 2, 3, 4, 5, 6, 7, 8]

/-- The last fragment: offset 1 (8 octets), More Fragments clear, octets 9 to 16. -/
def fragment2 : Bytes :=
  withChecksum [0x45, 0, 0, 28, 0, 7, 0, 1, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    [9, 10, 11, 12, 13, 14, 15, 16]

/-- The two fragments, arriving at times 0 and 1. -/
def arrivals : List (Nat × Ipv4Datagram) := [(0, meaningOf fragment1), (1, meaningOf fragment2)]

theorem arrivals_wire : ∀ f ∈ arrivals.map Prod.snd,
    ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f := by
  have w1 := wire_of_plainValid (b := fragment1) (by decide +kernel) (by decide +kernel)
  have w2 := wire_of_plainValid (b := fragment2) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [arrivals, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨_, w1⟩
  · exact ⟨_, w2⟩

theorem arrivals_complete : Ipv4FragmentsComplete (arrivals.map Prod.snd) 16 := by
  unfold Ipv4FragmentsComplete Ipv4Whole SameIpv4Datagram fragStart fragEnd
  decide +kernel

theorem arrivals_trace : Ipv4DeadlineTrace (fixedDeadline 60) arrivals := by
  intro i t f h
  match i, h with
  | 0, h => simp [arrivals] at h; obtain ⟨rfl, -⟩ := h; simp [arrivals, fixedDeadline]
  | 1, h =>
    simp [arrivals] at h; obtain ⟨rfl, -⟩ := h
    refine ⟨by simp [arrivals, fixedDeadline], by simp [arrivals, fixedDeadline], ?_⟩
    intro j u g lt hj
    match j, hj with
    | 0, hj => simp [arrivals] at hj; omega
  | i + 2, h => simp [arrivals] at h

/-- The timed reassembler delivers the two fragments as one datagram: the
whole data, the first fragment's header with More Fragments clear and Total
Length 36. -/
theorem reassembler_delivers_example :
    ∃ r, timedReasm 60 1 arrivals = some r ∧ r.payload = (List.range 16).map (fun k => UInt8.ofNat (k + 1)) ∧
      r.header.mf = false ∧ r.header.totalLength.toNat = 36 := by
  have contract := timedReassembler_contract 60 (by decide)
  obtain ⟨r, hr⟩ := contract.delivers_576 1 arrivals 16 (meaningOf fragment1) arrivals_trace
    (by simp [arrivals]) (by simp [arrivals, fixedDeadline]) arrivals_complete arrivals_wire
    (by unfold arrivals meaningOf; decide +kernel) (by unfold arrivals meaningOf; decide +kernel)
    (by simp [arrivals]) (by unfold meaningOf fragStart; decide +kernel)
    (by unfold meaningOf ipv4MinReassembly; decide +kernel)
  refine ⟨r, hr, ?_⟩
  unfold timedReasm at hr
  split at hr
  · have built : build (arrivals.map Prod.snd) = some r := hr
    have value : (build (arrivals.map Prod.snd)).map
        (fun r => (r.payload, r.header.mf, r.header.totalLength.toNat)) =
        some ((List.range 16).map (fun k => UInt8.ofNat (k + 1)), false, 36) := by
      unfold arrivals meaningOf
      decide +kernel
    rw [built] at value
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at value
    exact value
  · cases hr

/-- The reassembler that never delivers breaks the timed contract. -/
theorem noDelivery_not_timed_contract (deadline : List (Nat × Ipv4Datagram) → Nat)
    (retained : Nat → List (Nat × Ipv4Datagram) → List (Nat × Ipv4Datagram))
    (h60 : deadline = fixedDeadline 60) :
    ¬ Ipv4TimedReassemblyContract deadline (fun _ _ => none) retained := by
  intro c
  subst h60
  obtain ⟨r, hr⟩ := c.delivers_576 1 arrivals 16 (meaningOf fragment1) arrivals_trace
    (by simp [arrivals]) (by simp [arrivals, fixedDeadline]) arrivals_complete arrivals_wire
    (by unfold arrivals meaningOf; decide +kernel) (by unfold arrivals meaningOf; decide +kernel)
    (by simp [arrivals]) (by unfold meaningOf fragStart; decide +kernel)
    (by unfold meaningOf ipv4MinReassembly; decide +kernel)
  cases hr

/-- The reassembler that never delivers breaks the fixed-timeout contract,
whatever the timeout. -/
theorem noDelivery_not_contract (T : Nat) (atLeast : 2 ≤ T) :
    ¬ Ipv4ReassemblyContract T (fun _ => none) := by
  intro c
  obtain ⟨r, hr⟩ := c.delivers_576 arrivals 16 (meaningOf fragment1) arrivals_complete
    arrivals_wire (by unfold arrivals meaningOf; decide +kernel)
    (by unfold arrivals meaningOf; decide +kernel)
    (by
      intro a ha c hc
      simp only [arrivals, List.mem_cons, List.not_mem_nil, or_false] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp only <;> omega)
    (by simp [arrivals]) (by unfold meaningOf fragStart; decide +kernel)
    (by unfold meaningOf ipv4MinReassembly; decide +kernel)
  cases hr

end Witness
end FictionetSpec.Ip
