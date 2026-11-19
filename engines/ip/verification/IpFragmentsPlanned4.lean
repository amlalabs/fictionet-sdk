import IpFragmentCharge4
import IpFragmentPacket4
import IpCopiedOptions4
import IpRustSendFragments4

namespace IpSpec

/-- Once fuel covers the area, extra fuel does not change its options. -/
theorem optionList_fuel (fuel other : Nat) (area : List UInt8)
    (enough : area.length ≤ fuel) (enoughOther : area.length ≤ other) :
    optionList fuel area = optionList other area := by
  induction fuel generalizing other area with
  | zero =>
    have empty : area = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty, optionList]
  | succ fuel ih =>
    cases area with
    | nil => simp [optionList]
    | cons kind rest =>
      cases other with
      | zero => simp at enoughOther
      | succ other =>
        simp only [optionList]
        split
        · rfl
        · split
          · exact ih other rest (by simp_all) (by simp_all)
          · cases rest with
            | nil => rfl
            | cons length data =>
              dsimp only
              congr 1
              apply ih
              · simp only [List.length_cons] at enough
                simp only [List.length_drop]
                omega
              · simp only [List.length_cons] at enoughOther
                simp only [List.length_drop]
                omega

/-- An emitted empty header fixes the length of its stamped option area. -/
theorem emits4_origin_length (m : Machine) (req : Send) (G : List UInt8)
    (emits : Emits4 m { req with payload := [] } G) :
    (originOptions4 m req).length = 4 * ((req.options.length + 3) / 4) := by
  have gl : G.length = 20 + 4 * ((req.options.length + 3) / 4) := by
    simpa only [Send.options, Send.payload, List.length_nil, Nat.add_zero] using emits.1
  have options := emits.2.2.2.2.2.2.2.2.2.2.2.2.1
  change FictionetSpec.Ip.slice G 20 (20 + 4 * ((req.options.length + 3) / 4) - 20) =
    originOptions4 m req at options
  have lower := stampArea_length_ge m.now (some req.source) true
    (paddedOptions4 req).length (paddedOptions4 req)
  change (paddedOptions4 req).length ≤ (originOptions4 m req).length at lower
  have upper : (originOptions4 m req).length ≤ 4 * ((req.options.length + 3) / 4) := by
    rw [← options]
    simp only [FictionetSpec.Ip.slice, List.length_take, List.length_drop]
    omega
  simp only [paddedOptions4, List.length_append, List.length_replicate] at lower
  omega

end IpSpec

namespace IpRust
open FictionetSpec.Ip (slice)

set_option maxHeartbeats 1000000

/-- The fragments `transmit_fragments` sends for `req` under Identification
`id`: fragment `k` of the plan is the first header `G1` (every option) or a
later header `G2` (the copied options) with its Identification, Total
Length, More Fragments and Fragment Offset set and its checksum, then the
plan's piece of the data. They are fragments `Fragments4` admits, cut as
`fragmentPlan4` cuts them (RFC 791 3.1, 3.2). -/
theorem planned_fragments4 (cfg : IpSpec.Config) (m : IpSpec.Machine) (req : IpSpec.Send)
    (G1 G2 : List UInt8) (id : Nat)
    (emits1 : IpSpec.Emits4 m { req with payload := [] } G1)
    (emits2 : IpSpec.Emits4 m { req with options := IpSpec.copiedOptions4 m req, payload := [] } G2)
    (o40 : req.options.length ≤ 40)
    (ovalid : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.originOptions4 m req) e true)
    (hid : id < 65536) (free : IpSpec.IdTaken m req id = false)
    (first8 : 8 ≤ (IpSpec.emtuS4 cfg m req.source req.destination req.tos - G1.length) / 8 * 8)
    (later8 : 8 ≤ (IpSpec.emtuS4 cfg m req.source req.destination req.tos - G2.length) / 8 * 8)
    (pos : 0 < req.payload.length)
    (tot : 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535) :
    let E := IpSpec.emtuS4 cfg m req.source req.destination req.tos
    let F := (E - G1.length) / 8 * 8
    let T := (E - G2.length) / 8 * 8
    let c := IpSpec.planCount req.payload.length (E - G1.length) F T (E - G2.length)
    let pk := fun k => fragmentHead (if k = 0 then G1 else G2) id
      ((if k = 0 then G1 else G2).length +
        (IpSpec.planEnd req.payload.length F T c k - IpSpec.planStart F T k))
      (fragmentWord (decide (k + 1 < c)) (IpSpec.planStart F T k)) ++
      slice req.payload (IpSpec.planStart F T k)
        (IpSpec.planEnd req.payload.length F T c k - IpSpec.planStart F T k)
    IpSpec.Fragments4 cfg m req id ((List.range c).map pk) ∧
      ((List.range c).map pk).map (fun p => (FictionetSpec.Ip.v4Ihl p * 4,
        (IpSpec.piece4 p).start, (IpSpec.piece4 p).finish)) =
        IpSpec.fragmentPlan4 cfg m req req.payload.length := by
  let E := IpSpec.emtuS4 cfg m req.source req.destination req.tos
  let F := (E - G1.length) / 8 * 8
  let T := (E - G2.length) / 8 * 8
  let c := IpSpec.planCount req.payload.length (E - G1.length) F T (E - G2.length)
  let st := IpSpec.planStart F T
  let en := IpSpec.planEnd req.payload.length F T c
  let G := fun k => if k = 0 then G1 else G2
  let D := fun k => slice req.payload (st k) (en k - st k)
  let more := fun k => decide (k + 1 < c)
  let pk := fun k => fragmentHead (G k) id ((G k).length + (en k - st k))
    (fragmentWord (more k) (st k)) ++ D k
  change IpSpec.Fragments4 cfg m req id ((List.range c).map pk) ∧ _
  have len1 : G1.length = 20 + 4 * ((req.options.length + 3) / 4) := by
    simpa only [IpSpec.Send.options, IpSpec.Send.payload, List.length_nil, Nat.add_zero] using emits1.1
  have len2 : G2.length = 20 + 4 * (((IpSpec.copiedOptions4 m req).length + 3) / 4) := by
    simpa only [IpSpec.Send.options, IpSpec.Send.payload, List.length_nil, Nat.add_zero] using emits2.1
  have olen := IpSpec.emits4_origin_length m req G1 emits1
  have area40 : (IpSpec.originOptions4 m req).length ≤ 40 := by rw [olen]; omega
  have copiedLe : (IpSpec.copiedOptions4 m req).length ≤ (IpSpec.originOptions4 m req).length :=
    le_trans (IpSpec.flatten_filter_le _ _) (IpSpec.optionList_flatten_le _ _)
  have copied40 : (IpSpec.copiedOptions4 m req).length ≤ 40 := by omega
  have headerLe : G2.length ≤ G1.length := by
    have := IpSpec.later_header_le m req (by rw [olen]; omega)
    omega
  have framed := (IpSpec.Interface.sender_options_facts _ ovalid).1
  have wire1 : IpSpec.wireOptions4 m { req with payload := [] } =
      IpSpec.originOptions4 m req := rfl
  have wire2 : IpSpec.wireOptions4 m
      { req with options := IpSpec.copiedOptions4 m req, payload := [] } =
      IpSpec.copiedArea (IpSpec.originOptions4 m req) ++
        List.replicate (4 * (((IpSpec.copiedOptions4 m req).length + 3) / 4) -
          (IpSpec.copiedOptions4 m req).length) 0 := by
    exact IpSpec.stampArea_copied m.now (some req.source) true _ area40 framed _
  have cp : 0 < c := by
    unfold c IpSpec.planCount
    split
    · exact Nat.zero_lt_one
    · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right _ _)
  have facts (k : Nat) (hk : k < c) := IpSpec.plan_facts first8 later8 pos hk
  have dlen (k : Nat) (hk : k < c) : (D k).length = en k - st k := by
    have h := facts k hk
    change st k < en k ∧ en k ≤ req.payload.length ∧ _ at h
    simp only [D, slice, List.length_take, List.length_drop]
    omega
  have start (k : Nat) (hk : k < c) : 8 * (st k / 8) = st k := by
    have h := (facts k hk).2.2.2.2.2.2
    change st k % 8 = 0 at h
    omega
  have packet (k : Nat) (hk : k < c) :
      IpSpec.WellFormed4 (pk k) ∧
      (pk k).length = FictionetSpec.Ip.v4TotalLength (pk k) ∧
      IpSpec.header4 (pk k) = FictionetSpec.Ip.withChecksum (IpSpec.header4 (pk k)) 10 ∧
      FictionetSpec.Ip.v4Ihl (pk k) * 4 = (G k).length ∧
      IpSpec.source4 (pk k) = req.source ∧ IpSpec.destination4 (pk k) = req.destination ∧
      FictionetSpec.Ip.v4Protocol (pk k) = req.protocol ∧ FictionetSpec.Ip.byteAt (pk k) 1 = req.tos ∧
      FictionetSpec.Ip.v4Ttl (pk k) = req.hopLimit.getD m.ttl ∧
      FictionetSpec.Ip.v4Identification (pk k) = id ∧ FictionetSpec.Ip.v4DF (pk k) = false ∧
      FictionetSpec.Ip.byteAt (pk k) 6 / 128 = 0 ∧
      (IpSpec.header4 (pk k)).drop 20 = (if k = 0 then IpSpec.originOptions4 m req else
        IpSpec.copiedArea (IpSpec.originOptions4 m req) ++
          List.replicate (4 * (((IpSpec.copiedOptions4 m req).length + 3) / 4) -
            (IpSpec.copiedOptions4 m req).length) 0) ∧
      IpSpec.piece4 (pk k) = { start := st k, bytes := D k, more := more k, ecn := FictionetSpec.Ip.byteAt (G k) 1 % 4 } ∧
      (pk k).length = (G k).length + (en k - st k) := by
    have h := facts k hk
    have total : (G k).length + (D k).length < 65536 := by
      rw [dlen k hk]
      have hg : (G k).length ≤ G1.length := by dsimp [G]; split <;> simp_all
      change st k < en k ∧ en k ≤ req.payload.length ∧ _ at h
      omega
    have offset : st k / 8 < 8192 := by
      change st k < en k ∧ en k ≤ req.payload.length ∧ _ at h
      omega
    let r := if k = 0 then { req with payload := [] } else
      { req with options := IpSpec.copiedOptions4 m req, payload := [] }
    have emitted : IpSpec.Emits4 m r (G k) := by
      dsimp [r, G]
      split <;> assumption
    have empty : r.payload = [] := by dsimp [r]; split <;> rfl
    have opts : r.options.length ≤ 40 := by dsimp [r]; split <;> assumption
    have fields := fragment_packet m r (G k) (D k) id (st k) (more k)
      emitted empty opts hid total offset
    have wire : IpSpec.wireOptions4 m r = (if k = 0 then IpSpec.originOptions4 m req else
        IpSpec.copiedArea (IpSpec.originOptions4 m req) ++
          List.replicate (4 * (((IpSpec.copiedOptions4 m req).length + 3) / 4) -
            (IpSpec.copiedOptions4 m req).length) 0) := by
      dsimp only [r]
      split <;> assumption
    have srcEq : r.source = req.source := by dsimp [r]; split <;> rfl
    have dstEq : r.destination = req.destination := by dsimp [r]; split <;> rfl
    have protoEq : r.protocol = req.protocol := by dsimp [r]; split <;> rfl
    have tosEq : r.tos = req.tos := by dsimp [r]; split <;> rfl
    have ttlEq : r.hopLimit = req.hopLimit := by dsimp [r]; split <;> rfl
    dsimp only at fields
    simp only [IpSpec.Send.source, IpSpec.Send.destination, IpSpec.Send.protocol,
      IpSpec.Send.tos, IpSpec.Send.hopLimit] at fields
    rw [srcEq, dstEq, protoEq, tosEq, ttlEq, wire, start k hk, dlen k hk] at fields
    obtain ⟨wf, length, _, checksum, ihl, src, dst, proto, tos, ttl, ident, df, reserved,
      options, piece, length'⟩ := fields
    refine ⟨wf, length, checksum, ihl, src, dst, proto, tos, ttl, ident, df, reserved,
      ?_, ?_, ?_⟩
    · exact options
    · simpa only [start k hk] using piece
    · simpa only [dlen k hk] using length'
  have shape (k : Nat) (hk : k < c) :
      (IpSpec.piece4 (pk k)).start = st k ∧ (IpSpec.piece4 (pk k)).bytes = D k ∧
      (IpSpec.piece4 (pk k)).more = more k ∧ (IpSpec.piece4 (pk k)).finish = en k := by
    have piece := (packet k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [piece]
    simp only [IpSpec.Fragment.finish, dlen k hk, true_and]
    have h := (facts k hk).1
    change st k < en k at h
    omega
  have assembly := IpSpec.pieces_reassemble req.payload
    (((List.range c).map pk).map IpSpec.piece4) st en
    (by
      intro k hk
      have kc : k < c := by simpa using hk
      simpa only [List.getElem_map, List.getElem_range] using
        And.intro (shape k kc).1 (And.intro (shape k kc).2.1
          (And.intro (Nat.le_of_lt (facts k kc).1) (facts k kc).2.1)))
    (by
      intro i j ij hj
      exact IpSpec.plan_ordered first8 later8 ij (by simpa using hj))
    (by
      intro x hx
      obtain ⟨k, hk, le, lt⟩ := IpSpec.plan_covers first8 later8 hx
      exact ⟨k, by simpa using hk, le, lt⟩)
  constructor
  · refine ⟨hid, ?_, ?_, ?_, ?_, assembly.2⟩
    · intro empty
      have h := congrArg List.length empty
      simp only [List.length_map, List.length_range, List.length_nil] at h
      omega
    · intro e member key
      unfold IpSpec.IdTaken at free
      have h := List.any_eq_false.mp free e member
      simp [IpSpec.Send.source, IpSpec.Send.destination, IpSpec.Send.protocol, key] at h
      omega
    · intro p member
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
      have kc := List.mem_range.mp hk
      obtain ⟨wf, length, checksum, ihl, src, dst, proto, tos, ttl, ident, df, reserved,
        options, piece, plen⟩ := packet k kc
      have h := facts k kc
      have hg : (G k).length ≤ E := by
        have froom := Nat.div_mul_le_self (E - G1.length) 8
        have lroom := Nat.div_mul_le_self (E - G2.length) 8
        dsimp [G]
        split <;> omega
      refine ⟨wf, length, checksum, ?_, src, dst, proto, tos, ttl, ident, df, reserved, ?_, ?_,
        ?_⟩
      · have cap := h.2.2.2.2.2.1
        change en k - st k ≤ E - (if k = 0 then G1.length else G2.length) at cap
        have gl : (G k).length = if k = 0 then G1.length else G2.length := by
          dsimp [G]; split <;> rfl
        change (pk k).length ≤ E
        omega
      · have offset : FictionetSpec.Ip.v4FragmentOffset (pk k) = 0 ↔ k = 0 := by
          have ps := (shape k kc).1
          change 8 * FictionetSpec.Ip.v4FragmentOffset (pk k) = st k at ps
          have stzero : st k = 0 ↔ k = 0 := by
            by_cases zero : k = 0
            · simp [st, IpSpec.planStart, zero]
            · have fp : 8 ≤ F := first8
              have positive : 0 < st k := by
                change 0 < (if k = 0 then 0 else F + (k - 1) * T)
                rw [ite_eq_right zero]
                omega
              exact ⟨by omega, fun bad => (zero bad).elim⟩
          constructor
          · intro zero
            exact stzero.mp (by omega)
          · intro zero
            have := stzero.mpr zero
            omega
        dsimp only
        unfold IpSpec.options4
        rw [ihl, options]
        by_cases zero : k = 0
        · rw [ite_eq_left (offset.mpr zero), ite_eq_left zero]
          exact IpSpec.optionList_fuel _ _ _ (by
            dsimp [G]; rw [ite_eq_left zero, len1, olen]; omega) area40
        · rw [ite_eq_right (fun h => zero (offset.mp h)), ite_eq_right zero]
          apply IpSpec.optionList_copied _ area40 framed
          have gl : (G k).length = G2.length := by simp [G, zero]
          rw [gl, len2]
          change (IpSpec.copiedOptions4 m req).length ≤ _
          omega
      · -- The option area is the stamped original (first) or its copied
        -- options zero padded (later), both ones a sender may write (RFC 791 3.1, 3.2).
        rw [options]
        split
        · exact ovalid
        · exact IpSpec.copied_sender _ area40 ovalid _
      · obtain ⟨_, _, hm, finish⟩ := shape k kc
        dsimp only
        rw [finish, hm, (shape k kc).2.1, dlen k kc]
        exact ⟨h.2.1, by simp only [more, decide_eq_true_eq]; exact h.2.2.1.symm,
          by simpa only [more, decide_eq_true_eq] using h.2.2.2.2.1,
          Nat.sub_pos_of_lt h.1⟩
    · exact List.pairwise_map.mp assembly.1
  · change ((List.range c).map pk).map (fun p => (FictionetSpec.Ip.v4Ihl p * 4,
        (IpSpec.piece4 p).start, (IpSpec.piece4 p).finish)) = _
    have plan : IpSpec.fragmentPlan4 cfg m req req.payload.length =
        IpSpec.plan4 E G1.length G2.length req.payload.length := by
      unfold IpSpec.fragmentPlan4
      rw [olen, ← len1, ← len2]
    rw [plan, IpSpec.plan4_eq_range first8 later8, List.map_map]
    apply List.map_congr_left
    intro k hk
    have kc := List.mem_range.mp hk
    have ihl := (packet k kc).2.2.2.1
    rw [Function.comp_apply, ihl, (shape k kc).1, (shape k kc).2.2.2]
    dsimp [G]
    split <;> rfl

end IpRust

#print axioms IpSpec.optionList_fuel
#print axioms IpSpec.emits4_origin_length
#print axioms IpRust.planned_fragments4
