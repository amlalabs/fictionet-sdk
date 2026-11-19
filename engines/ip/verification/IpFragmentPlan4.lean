import IpRustCommit

namespace IpSpec

/-- The number of fragments `Plan::new` makes (send.rs): one when the data
fits whole, else the first, then ceil(max(0, rest - last) / later) cut
ones, then the last. -/
def planCount (length whole first later last : Nat) : Nat :=
  if length ≤ whole then 1 else 2 + ((length - first - last) + later - 1) / later

/-- Where fragment `k` starts (`Plan::start`). -/
def planStart (first later k : Nat) : Nat := if k = 0 then 0 else first + (k - 1) * later

/-- Where fragment `k` ends (`Plan::end`): the last ends with the data. -/
def planEnd (length first later count k : Nat) : Nat :=
  if count ≤ k + 1 then length else planStart first later k + (if k = 0 then first else later)

private theorem cuts_le {r t n : Nat} (ht : 0 < t) :
    (r + t - 1) / t ≤ n ↔ r ≤ t * n := by
  exact ceilDiv_le_iff_le_mul ht

private theorem cuts_zero {r t : Nat} (ht : 0 < t) (hr : r = 0) :
    (r + t - 1) / t = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (cuts_le ht).mpr (by omega)

private theorem cuts_bounds {r t : Nat} (ht : 0 < t) :
    r ≤ ((r + t - 1) / t) * t ∧
      (0 < r → ((r + t - 1) / t) * t < r + t) := by
  let q := (r + t - 1) / t
  have upper : r ≤ t * q := (cuts_le ht).mp (Nat.le_refl q)
  refine ⟨?_, ?_⟩
  · change r ≤ q * t
    nlinarith
  intro hr
  have qp : 0 < q := by
    by_contra h
    have : q ≤ 0 := by omega
    have := (cuts_le ht).mp this
    omega
  have lower : ¬ r ≤ t * (q - 1) := by
    intro h
    have := (cuts_le ht).mpr h
    change q ≤ q - 1 at this
    omega
  have eq : t * (q - 1) + t = t * q := by
    calc
      t * (q - 1) + t = t * (q - 1 + 1) := by simp [Nat.mul_add]
      _ = t * q := by rw [Nat.sub_add_cancel qp]
  change q * t < r + t
  nlinarith

private theorem cuts_step {r t : Nat} (ht : 0 < t) (hr : 0 < r) :
    (r + t - 1) / t = (r - t + t - 1) / t + 1 := by
  by_cases h : r ≤ t
  · have z := cuts_zero ht (show r - t = 0 by omega)
    have one : (r + t - 1) / t ≤ 1 := (cuts_le ht).mpr (by omega)
    have bounds := cuts_bounds (r := r) ht
    rw [z]
    nlinarith [bounds.1]
  · have eq : r + t - 1 = (r - t + t - 1) + t := by omega
    rw [eq, Nat.add_div_right _ ht]

private theorem planRest_eq_range (later room step length start : Nat) (ht : 0 < step) :
    planRest4 later room step length start =
      (List.range (((length - start - room) + step - 1) / step + 1)).map
        (fun k => (later, start + k * step,
          if ((length - start - room) + step - 1) / step ≤ k then length
          else start + (k + 1) * step)) := by
  induction h : length - start using Nat.strong_induction_on generalizing start with
  | h n ih =>
    simp only [← h]
    rw [planRest4]
    by_cases fits : length - start ≤ room
    · have z := cuts_zero ht (show length - start - room = 0 by omega)
      simp only [fits, ↓reduceDIte, z]
      simp
    · have rpos : 0 < length - start - room := by omega
      have stepEq := cuts_step ht rpos
      have subEq : length - (start + step) - room = length - start - room - step := by omega
      have decrease : length - (start + step) < n := by omega
      simp only [fits, ↓reduceDIte, show step ≠ 0 by omega]
      rw [ih _ decrease _ rfl, subEq, stepEq]
      conv_rhs => rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      congr 1
      · simp only [Nat.zero_mul, Nat.add_zero]
        rw [ite_eq_right (Nat.not_succ_le_zero _)]
        simp
      · apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_le_add_iff_right,
          Nat.add_mul, Nat.one_mul]
        congr 2
        · omega
        · split <;> simp_all; omega

/-- `plan4` is the Rust plan, entry by entry. -/
theorem plan4_eq_range {E f l L : Nat} (fr : 8 ≤ (E - f) / 8 * 8) (lr : 8 ≤ (E - l) / 8 * 8) :
    plan4 E f l L =
      (List.range (planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l))).map
        (fun k => (if k = 0 then f else l, planStart ((E - f) / 8 * 8) ((E - l) / 8 * 8) k,
          planEnd L ((E - f) / 8 * 8) ((E - l) / 8 * 8)
            (planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l)) k)) := by
  have fp : 0 < (E - f) / 8 * 8 := by omega
  have tp : 0 < (E - l) / 8 * 8 := by omega
  by_cases fits : L ≤ E - f
  · simp [plan4, planCount, planStart, planEnd, fits]
  · rw [plan4, ite_eq_right fits, planRest_eq_range _ _ _ _ _ tp]
    simp only [planCount, fits, ↓reduceIte]
    conv_rhs => rw [show 2 + ((L - (E - f) / 8 * 8 - (E - l) + (E - l) / 8 * 8 - 1) /
        ((E - l) / 8 * 8)) =
        (((L - (E - f) / 8 * 8 - (E - l) + (E - l) / 8 * 8 - 1) /
        ((E - l) / 8 * 8)) + 1) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    · simp [planStart, planEnd]
    · apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, planStart, planEnd, Nat.succ_ne_zero, ↓reduceIte,
        Nat.succ_sub_one, Nat.succ_eq_add_one]
      congr 2
      split <;> split <;> simp_all [Nat.add_mul] <;> omega

private theorem plan_core_facts {L W F T R k : Nat} (fp : 0 < F) (tp : 0 < T)
    (fw : F ≤ W) (tr : T ≤ R) (pos : 0 < L) (hk : k < planCount L W F T R) :
    let c := planCount L W F T R
    planStart F T k < planEnd L F T c k ∧
    planEnd L F T c k ≤ L ∧
    (planEnd L F T c k < L ↔ k + 1 < c) ∧
    (k + 1 < c → planEnd L F T c k = planStart F T (k + 1)) ∧
    planEnd L F T c k - planStart F T k ≤ (if k = 0 then W else R) := by
  dsimp only
  by_cases fits : L ≤ W
  · have kz : k = 0 := by simp [planCount, fits] at hk; omega
    simp [planCount, fits, kz, planStart, planEnd, pos]
  · let q := (L - F - R + T - 1) / T
    have count : planCount L W F T R = 2 + q := by simp [planCount, fits, q]
    have upper : L ≤ F + q * T + R := by
      have := (cuts_bounds (r := L - F - R) tp).1
      change L - F - R ≤ q * T at this
      omega
    have lower : F + q * T < L := by
      by_cases rz : L - F - R = 0
      · have qz : q = 0 := cuts_zero tp rz
        rw [qz]; omega
      · have := (cuts_bounds (r := L - F - R) tp).2 (by omega)
        change q * T < L - F - R + T at this
        omega
    rw [count] at hk ⊢
    by_cases kz : k = 0
    · subst k
      have fl : F < L := by omega
      have cn : 1 < 2 + q := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
      simpa [planStart, planEnd, Nat.not_le.mpr cn, cn, fl, fp] using And.intro fl.le fw
    · have next : planStart F T (k + 1) = F + k * T := by simp [planStart]
      have size : planStart F T k + T = F + k * T := by
        simp only [planStart, kz, ↓reduceIte]
        have eq : (k - 1) * T + T = k * T := by
          calc
            (k - 1) * T + T = (k - 1 + 1) * T := by simp [Nat.add_mul]
            _ = k * T := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        omega
      by_cases last : 2 + q ≤ k + 1
      · have keq : k - 1 = q := by omega
        have start : planStart F T k = F + q * T := by simp [planStart, kz, keq]
        have endEq : planEnd L F T (2 + q) k = L := by simp [planEnd, last]
        rw [endEq, start]
        refine ⟨lower, Nat.le_refl _, ⟨fun h => by omega, fun h => by omega⟩,
          (fun h => by omega), ?_⟩
        simp only [kz, ↓reduceIte]
        omega
      · have kq : k ≤ q := by omega
        have mulLe := Nat.mul_le_mul_right T kq
        have endEq : planEnd L F T (2 + q) k = F + k * T := by
          simp only [planEnd, last, kz, ↓reduceIte]
          exact size
        rw [endEq]
        refine ⟨by omega, by omega, ⟨fun _ => by omega, fun _ => by omega⟩,
          fun _ => next.symm, ?_⟩
        simp only [kz, ↓reduceIte]
        omega

/-- The plan's pieces, for `k` below the count, with data (`0 < L`). -/
theorem plan_facts {E f l L k : Nat} (fr : 8 ≤ (E - f) / 8 * 8) (lr : 8 ≤ (E - l) / 8 * 8)
    (pos : 0 < L)
    (hk : k < planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l)) :
    let F := (E - f) / 8 * 8
    let T := (E - l) / 8 * 8
    let c := planCount L (E - f) F T (E - l)
    planStart F T k < planEnd L F T c k ∧
    planEnd L F T c k ≤ L ∧
    (planEnd L F T c k < L ↔ k + 1 < c) ∧
    (k + 1 < c → planEnd L F T c k = planStart F T (k + 1)) ∧
    (k + 1 < c → (planEnd L F T c k - planStart F T k) % 8 = 0) ∧
    planEnd L F T c k - planStart F T k ≤ E - (if k = 0 then f else l) ∧
    planStart F T k % 8 = 0 := by
  dsimp only
  obtain ⟨positive, bound, strict, next, capacity⟩ := plan_core_facts
    (by omega : 0 < (E - f) / 8 * 8) (by omega : 0 < (E - l) / 8 * 8)
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _) pos hk
  refine ⟨positive, bound, strict, next, ?_, ?_, ?_⟩
  · intro h
    have nh : ¬ planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l) ≤ k + 1 := by omega
    simp only [planEnd, nh, ↓reduceIte, Nat.add_sub_cancel_left]
    split <;> simp
  · by_cases kz : k = 0 <;> simpa [kz] using capacity
  · unfold planStart
    split <;> simp [Nat.add_mod, Nat.mul_mod]

/-- Pieces earlier in the plan end before later ones start. -/
theorem plan_ordered {E f l L i j : Nat} (fr : 8 ≤ (E - f) / 8 * 8) (lr : 8 ≤ (E - l) / 8 * 8)
    (ij : i < j) (hj : j < planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l)) :
    planEnd L ((E - f) / 8 * 8) ((E - l) / 8 * 8)
        (planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l)) i ≤
      planStart ((E - f) / 8 * 8) ((E - l) / 8 * 8) j := by
  have hi : i + 1 < planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l) := by omega
  have jz : j ≠ 0 := by omega
  have monotone : planStart ((E - f) / 8 * 8) ((E - l) / 8 * 8) (i + 1) ≤
      planStart ((E - f) / 8 * 8) ((E - l) / 8 * 8) j := by
    simp only [planStart, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, jz, ↓reduceIte,
      Nat.add_sub_cancel]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have pos : 0 < L := by
    by_contra h
    have : L = 0 := by omega
    simp [planCount, this] at hj
    omega
  rw [(plan_facts fr lr pos (by omega : i < planCount L (E - f)
    ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l))).2.2.2.1 hi]
  exact monotone

/-- Every data octet is in some piece. -/
theorem plan_covers {E f l L x : Nat} (fr : 8 ≤ (E - f) / 8 * 8) (lr : 8 ≤ (E - l) / 8 * 8)
    (hx : x < L) :
    ∃ k, k < planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l) ∧
      planStart ((E - f) / 8 * 8) ((E - l) / 8 * 8) k ≤ x ∧
      x < planEnd L ((E - f) / 8 * 8) ((E - l) / 8 * 8)
        (planCount L (E - f) ((E - f) / 8 * 8) ((E - l) / 8 * 8) (E - l)) k := by
  let F := (E - f) / 8 * 8
  let T := (E - l) / 8 * 8
  let c := planCount L (E - f) F T (E - l)
  have cp : 0 < c := by
    unfold c planCount
    split
    · exact Nat.zero_lt_one
    · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right _ _)
  have existsEnd : ∃ k, k < c ∧ x < planEnd L F T c k := by
    refine ⟨c - 1, by omega, ?_⟩
    simpa [planEnd, show c ≤ c - 1 + 1 by omega] using hx
  let k := Nat.find existsEnd
  have hk := Nat.find_spec existsEnd
  refine ⟨k, hk.1, ?_, hk.2⟩
  by_cases kz : k = 0
  · simp [kz, planStart]
  · have prev : k - 1 < k := by omega
    have notEnd := Nat.find_min existsEnd prev
    have pk : k - 1 < c := by omega
    have endLe : planEnd L F T c (k - 1) ≤ x := by omega
    have next := (plan_facts fr lr (by omega : 0 < L) pk).2.2.2.1
      (by change k - 1 + 1 < c; omega)
    have eq : k - 1 + 1 = k := by omega
    rw [eq] at next
    exact next ▸ endLe

/-- Fragments cut at given starts and ends from `payload`, the ends of
earlier ones at most the starts of later ones and every octet in one,
are pairwise apart and reassemble `payload`. -/
theorem pieces_reassemble (payload : List UInt8) (fs : List Fragment) (st en : Nat → Nat)
    (each : ∀ k (hk : k < fs.length), fs[k].start = st k ∧
      fs[k].bytes = FictionetSpec.Ip.slice payload (st k) (en k - st k) ∧ st k ≤ en k ∧
      en k ≤ payload.length)
    (ordered : ∀ i j, i < j → j < fs.length → en i ≤ st j)
    (covers : ∀ x, x < payload.length → ∃ k, k < fs.length ∧ st k ≤ x ∧ x < en k) :
    fs.Pairwise (fun a b => a.finish ≤ b.start ∨ b.finish ≤ a.start) ∧
      Reassembles fs payload.length payload := by
  have finish : ∀ k (hk : k < fs.length), fs[k].finish = en k := by
    intro k hk
    obtain ⟨start, bytes, le, bound⟩ := each k hk
    simp only [Fragment.finish, start, bytes, FictionetSpec.Ip.slice,
      List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega)]
    omega
  constructor
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    exact Or.inl (by rw [finish i hi, (each j hj).1]; exact ordered i j ij hj)
  · refine ⟨rfl, ?_⟩
    intro x byte atByte
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp atByte
    obtain ⟨k, hk, le, lt⟩ := covers x inside
    refine ⟨fs[k], List.getElem_mem hk, ?_⟩
    obtain ⟨start, bytes, _, _⟩ := each k hk
    simp only [Fragment.byteAt, start, le, ↓reduceIte, bytes, FictionetSpec.Ip.slice,
      List.getElem?_take, List.getElem?_drop]
    rw [ite_eq_left (by omega), show st k + (x - st k) = x by omega]
    exact atByte

end IpSpec

namespace IpRust
open Aeneas Aeneas.Std Result fictionet_engine_ip
open TableProofs (ok_of_spec)

/-- `Plan::new` in `transmit_fragments`. -/
theorem plan_new_spec (length whole first later last : U64) (fw : first.val ≤ whole.val)
    (pos : 0 < later.val) (small : length.val + 2 < 2 ^ 64) :
    ∃ c : U64, send.Plan.new length whole first later last =
        ok { length := length, first := first, later := later, count := c } ∧
      c.val = IpSpec.planCount length.val whole.val first.val later.val last.val := by
  have cmp := UScalar.le_equiv length whole
  by_cases fits : length.val ≤ whole.val
  · refine ⟨1#u64, ?_, ?_⟩
    · simp [send.Plan.new, cmp, fits]
    · simp [IpSpec.planCount, fits]
  · obtain ⟨rest, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := length) (y := first) (by omega))
    obtain ⟨over, ho, hov⟩ : ∃ over : U64,
        (if rest > last then rest - last else ok 0#u64) = ok over ∧
        over.val = length.val - first.val - last.val := by
      by_cases gt : rest > last
      · have gtval := (UScalar.lt_equiv last rest).mp gt
        obtain ⟨o, ho, hov⟩ := ok_of_spec (U64.sub_spec (x := rest) (y := last) (by omega))
        exact ⟨o, by simp [gt, ho], by rw [hov.1, hrv.1]⟩
      · have le : rest.val ≤ last.val := by
          by_contra h
          exact gt ((UScalar.lt_equiv last rest).mpr (by omega))
        exact ⟨0#u64, by simp [gt], by simp; omega⟩
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (UScalar.div_ceil.spec over later (by omega))
    have qle : q.val ≤ over.val := by
      rw [hqv]
      apply (ceilDiv_le_iff_le_mul pos).mpr
      nlinarith
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (U64.add_spec (x := 2#u64) (y := q)
      (by simp; rw [hov] at qle; scalar_tac))
    refine ⟨c, ?_, ?_⟩
    · simp only [send.Plan.new, cmp, fits, ↓reduceIte, hr, bind_ok]
      rw [ho, bind_ok, core.num.U64.div_ceil, hq, bind_ok, hc, bind_ok]
    · rw [hcv, hqv, Nat.ceilDiv_eq_add_pred_div, hov]
      simp [IpSpec.planCount, fits]

theorem plan_start_spec (p : send.Plan) (k : U64)
    (small : p.first.val + k.val * p.later.val < 2 ^ 64) :
    ∃ v : U64, send.Plan.start p k = ok v ∧ v.val = IpSpec.planStart p.first.val p.later.val k.val := by
  have zero : (k = 0#u64) ↔ k.val = 0 := by simp [UScalar.eq_equiv]
  by_cases kz : k.val = 0
  · exact ⟨0#u64, by simp [send.Plan.start, zero, kz], by simp [IpSpec.planStart, kz]⟩
  · obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.sub_spec (x := k) (y := 1#u64) (by simp; omega))
    have iv : i.val = k.val - 1 := by simpa using hiv.1
    have mulLe : i.val * p.later.val ≤ k.val * p.later.val :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (U64.mul_spec (x := i) (y := p.later) (by scalar_tac))
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (U64.add_spec (x := p.first) (y := m)
      (by rw [hmv]; scalar_tac))
    refine ⟨v, by simp [send.Plan.start, zero, kz, hi, hm, hv], ?_⟩
    simp [IpSpec.planStart, kz, hvv, hmv, iv]

theorem plan_end_spec (p : send.Plan) (k : U64) (hk : k.val + 1 < 2 ^ 64)
    (small : p.first.val + (k.val + 1) * p.later.val < 2 ^ 64) :
    ∃ v : U64, send.Plan.end p k = ok v ∧
      v.val = IpSpec.planEnd p.length.val p.first.val p.later.val p.count.val k.val := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
  have iv : i.val = k.val + 1 := by simpa using hiv
  have cmp : (i ≥ p.count) ↔ p.count.val ≤ k.val + 1 := by
    simp only [ge_iff_le, UScalar.le_equiv, iv]
  have zero : (k = 0#u64) ↔ k.val = 0 := by simp [UScalar.eq_equiv]
  by_cases last : p.count.val ≤ k.val + 1
  · exact ⟨p.length, by simp only [send.Plan.end, hi, bind_ok, cmp, last, ↓reduceIte],
      by simp [IpSpec.planEnd, last]⟩
  · have startSmall : p.first.val + k.val * p.later.val < 2 ^ 64 := by
      have mulLe : k.val * p.later.val ≤ (k.val + 1) * p.later.val :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨s, hs, hsv⟩ := plan_start_spec p k startSmall
    by_cases kz : k.val = 0
    · have sv : s.val = 0 := by simp [IpSpec.planStart, kz] at hsv; exact hsv
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (U64.add_spec (x := s) (y := p.first)
        (by rw [sv]; scalar_tac))
      refine ⟨v, ?_, ?_⟩
      · simp only [send.Plan.end, hi, bind_ok, cmp, last, ↓reduceIte]
        simp only [zero, kz, ↓reduceIte, hs, bind_ok, hv]
      · simp only [IpSpec.planEnd, last, ↓reduceIte, hvv, hsv]
        simp [kz]
    · have sv : s.val = p.first.val + (k.val - 1) * p.later.val := by
        simpa [IpSpec.planStart, kz] using hsv
      have mulLe : (k.val - 1) * p.later.val + p.later.val ≤ (k.val + 1) * p.later.val := by
        simpa only [Nat.add_mul, Nat.one_mul] using
          (Nat.mul_le_mul_right p.later.val (show k.val - 1 + 1 ≤ k.val + 1 by omega))
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (U64.add_spec (x := s) (y := p.later)
        (by rw [sv]; scalar_tac))
      refine ⟨v, by simp only [send.Plan.end, hi, bind_ok, cmp, last, ↓reduceIte, zero, kz, hs, hv], ?_⟩
      simp only [IpSpec.planEnd, last, ↓reduceIte, hvv, hsv, kz]

end IpRust

#print axioms IpSpec.plan4_eq_range
#print axioms IpSpec.plan_facts
#print axioms IpSpec.plan_ordered
#print axioms IpSpec.plan_covers
#print axioms IpSpec.pieces_reassemble
#print axioms IpRust.plan_new_spec
#print axioms IpRust.plan_start_spec
#print axioms IpRust.plan_end_spec
