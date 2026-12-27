import FictionetEngineDns
import Library

/-! # `responder::Server::new`, the one place proofs read it

`Server::new` refuses a configuration whose UDP payload is below 512, a
section arena of fewer than 2 or more than 65,536 rows, and a stage arena
shorter than the octets, two names per reply record and `STAGE_FIXED` need
or too close to the end of the address space (`stage_fits`). Otherwise it
makes a server with nothing stored, the given configuration and arenas, and
a fresh scratch. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all
private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem sub_val {a b r : Std.Usize} (e : a - b = ok r) : r.val = a.val - b.val := by
  have h := UScalar.sub_equiv a b
  rw [e] at h
  simp at h
  omega

private theorem mul_val {a b r : Std.Usize} (e : a * b = ok r) : r.val = a.val * b.val := by
  have h := UScalar.mul_equiv a b
  change UScalar.mul a b = ok r at e
  rw [e] at h
  simp at h
  exact h.2.1

section
variable {M Z R B O S X : Type}

/-- The stage `need` the arenas ask for: the octet arena's length, two names
of `NAME_MAX` per reply record (every section row but the first) and
`STAGE_FIXED`; the section arena has 2 to 65,536 rows. -/
inductive Need (mem : responder.Memory M Z R B O S X)
    (arenas : responder.Arenas M Z R B O S X) (need : Std.Usize) : Prop
  | sized {octets : Slice Std.U8} {sections : Slice fictionet_proto_dns.dns_message.Record}
      {fixed : Std.Usize}
      (viewOctets : mem.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref arenas.octets = ok octets)
      (viewSections : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref arenas.sections =
        ok sections)
      (least : 2 ≤ sections.length) (most : sections.length ≤ 65536)
      (stageFixed : responder.STAGE_FIXED = ok fixed)
      (sum : need.val = octets.length +
        (sections.length - 1) * 2 * responder.names.NAME_MAX.val + fixed.val)

/-- The server `new` makes: nothing stored, the configuration, the arenas and
the scratch. -/
structure Made (config : responder.Config) (arenas : responder.Arenas M Z R B O S X)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (s : responder.Server M Z R B O S X) :
    Prop where
  zones_len : s.zones_len = 0#usize
  records_len : s.records_len = 0#usize
  blocked_len : s.blocked_len = 0#usize
  octets_len : s.octets_len = 0#usize
  config : s.config = config
  truncate : s.truncate = .AsNeeded
  arenas : s.arenas = arenas
  scratch : s.scratch = scratch

/-- What `Server::new` answers, one constructor per outcome. -/
inductive New (mem : responder.Memory M Z R B O S X) (config : responder.Config)
    (arenas : responder.Arenas M Z R B O S X) : Option (responder.Server M Z R B O S X) → Prop
  /-- The UDP payload is below 512. -/
  | payload (small : config.udp_payload < 512#u16) : New mem config arenas none
  /-- The no-cookie UDP reply cap is below 512. -/
  | nocookie (big : ¬ config.udp_payload < 512#u16)
      (small : config.nocookie_udp_bytes_max < 512#u16) : New mem config arenas none
  /-- The section arena has fewer than 2 or more than 65,536 rows. -/
  | rows {octets : Slice Std.U8} {sections : Slice fictionet_proto_dns.dns_message.Record}
      (big : ¬ config.udp_payload < 512#u16)
      (nocookieBig : ¬ config.nocookie_udp_bytes_max < 512#u16)
      (viewOctets : mem.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref arenas.octets = ok octets)
      (viewSections : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref arenas.sections =
        ok sections)
      (count : sections.length < 2 ∨ 65536 < sections.length) : New mem config arenas none
  /-- The stage is shorter than the need, or too close to the end of the
  address space. -/
  | short {need : Std.Usize} {stage : Slice Std.U8} {fits : Bool}
      (big : ¬ config.udp_payload < 512#u16)
      (nocookieBig : ¬ config.nocookie_udp_bytes_max < 512#u16) (sized : Need mem arenas need)
      (viewStage : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref arenas.stage = ok stage)
      (checked : responder.stage_fits (Slice.len stage) = ok fits)
      (refused : stage.length < need.val ∨ fits = false) : New mem config arenas none
  /-- The server is made. -/
  | made {need : Std.Usize} {stage : Slice Std.U8}
      {scratch : fictionet_proto_dns.dns_message.Scratch} {s : responder.Server M Z R B O S X}
      (big : ¬ config.udp_payload < 512#u16)
      (nocookieBig : ¬ config.nocookie_udp_bytes_max < 512#u16) (sized : Need mem arenas need)
      (viewStage : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref arenas.stage = ok stage)
      (checked : responder.stage_fits (Slice.len stage) = ok true)
      (room : need.val ≤ stage.length)
      (fresh : fictionet_proto_dns.dns_message.Scratch.new = ok scratch)
      (fields : Made config arenas scratch s) : New mem config arenas (some s)

/-- The effect lemma of `Server::new`. -/
theorem new_effect (mem : responder.Memory M Z R B O S X) (config : responder.Config)
    (arenas : responder.Arenas M Z R B O S X) (o : Option (responder.Server M Z R B O S X)) :
    responder.Server.new mem config arenas = ok o ↔ New mem config arenas o := by
  constructor
  · intro e
    unfold responder.Server.new at e
    by_cases hsmall : config.udp_payload < 512#u16
    · simp only [hsmall, ↓reduceIte, ok.injEq] at e
      subst e; exact .payload hsmall
    simp only [hsmall, ↓reduceIte] at e
    by_cases hnc : config.nocookie_udp_bytes_max < 512#u16
    · simp only [hnc, ↓reduceIte, ok.injEq] at e
      subst e; exact .nocookie hsmall hnc
    simp only [hnc, ↓reduceIte] at e
    obtain ⟨so, hso, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨ss, hss, e⟩ := Library.bind_eq_ok.mp e
    split at e
    · rename_i hc
      simp only [ok.injEq] at e
      subst e
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      exact .rows hsmall hnc hso hss (by scalar_tac)
    rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    obtain ⟨r1, hr1, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨i, hi, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨i1, hi1, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨i2, hi2, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨fx, hfx, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨need, hneed, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨st, hst, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨b, hb, e⟩ := Library.bind_eq_ok.mp e
    have vr1 := sub_val hr1
    have vi := mul_val hi
    have vi1 := mul_val hi1
    have vi2 := (add_iff _ _ _).mp hi2
    have vneed := (add_iff _ _ _).mp hneed
    have sized : Need mem arenas need := by
      refine .sized hso hss (by scalar_tac) (by scalar_tac) hfx ?_
      rw [vneed, vi2, vi1, vi, vr1]
      simp only [Slice.len_val]
      rfl
    split at e
    · rename_i hc2
      simp only [ok.injEq] at e
      subst e
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc2
      refine .short hsmall hnc sized hst hb ?_
      rcases hc2 with h | h
      · exact Or.inl (by scalar_tac)
      · exact Or.inr (by simpa using h)
    rename_i hc2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hc2
    obtain ⟨sc, hsc, e⟩ := Library.bind_eq_ok.mp e
    simp only [ok.injEq] at e
    subst e
    have hbt : b = true := by cases b <;> simp_all
    subst hbt
    exact .made hsmall hnc sized hst hb (by scalar_tac) hsc
      { zones_len := rfl, records_len := rfl, blocked_len := rfl, octets_len := rfl,
        config := rfl, truncate := rfl, arenas := rfl, scratch := rfl }
  · intro w
    unfold responder.Server.new
    match w with
    | .payload (small := small) => simp only [small, ↓reduceIte]
    | .nocookie (big := big) (small := small) =>
      simp only [big, small, ↓reduceIte]
    | .rows (octets := octets) (sections := sections) (big := big) (nocookieBig := nocookieBig)
        (viewOctets := viewOctets) (viewSections := viewSections) (count := count) =>
      simp only [big, nocookieBig, ↓reduceIte]
      rw [viewOctets, bind_ok, viewSections, bind_ok]
      have hc : (decide (Slice.len sections < 2#usize) ||
          decide (Slice.len sections > 65536#usize)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; scalar_tac
      simp only [hc, ↓reduceIte]
    | .short (need := need) (stage := stage) (fits := fits) (big := big) (nocookieBig := nocookieBig)
        (sized := sized) (viewStage := viewStage) (checked := checked) (refused := refused) =>
      match sized with
      | .sized (octets := octets) (sections := sections) (fixed := fixed) (viewOctets := viewOctets)
          (viewSections := viewSections) (least := least) (most := most) (stageFixed := stageFixed)
          (sum := sum) =>
      simp only [big, nocookieBig, ↓reduceIte]
      rw [viewOctets, bind_ok, viewSections, bind_ok]
      have hc : (decide (Slice.len sections < 2#usize) ||
          decide (Slice.len sections > 65536#usize)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; scalar_tac
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hnb : need.val ≤ Usize.max := by scalar_tac
      generalize hP : (sections.length - 1) * 2 * responder.names.NAME_MAX.val = P at sum
      obtain ⟨r1, hr1, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := Slice.len sections) (y := 1#usize) (by scalar_tac))
      have vr1 := sub_val hr1
      rw [hr1, bind_ok]
      obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.mul_spec (x := r1) (y := 2#usize) (by scalar_tac))
      have vi := mul_val hi
      rw [hi, bind_ok]
      have hp : i.val * responder.names.NAME_MAX.val = P := by
        rw [← hP, vi, vr1]; simp only [Slice.len_val]; rfl
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.mul_spec (x := i) (y := responder.names.NAME_MAX)
        (by rw [hp]; scalar_tac))
      have vi1 := mul_val hi1
      rw [hi1, bind_ok]
      obtain ⟨i2, hi2, -⟩ := ok_of_spec (UScalar.add_spec (x := Slice.len octets) (y := i1)
        (by rw [vi1, hp]; scalar_tac))
      have vi2 := (add_iff _ _ _).mp hi2
      rw [hi2, bind_ok, stageFixed, bind_ok,
        (add_iff i2 fixed need).mpr (by rw [vi2, vi1, hp]; scalar_tac), bind_ok, viewStage, bind_ok,
        checked, bind_ok]
      rcases refused with h | h
      · simp [show Slice.len stage < need by scalar_tac]
      · simp [h]
    | .made (need := need) (stage := stage) (scratch := scratch) (s := s) (big := big)
        (nocookieBig := nocookieBig) (sized := sized) (viewStage := viewStage) (checked := checked)
        (room := room) (fresh := fresh) (fields := fields) =>
      match sized with
      | .sized (octets := octets) (sections := sections) (fixed := fixed) (viewOctets := viewOctets)
          (viewSections := viewSections) (least := least) (most := most) (stageFixed := stageFixed)
          (sum := sum) =>
      simp only [big, nocookieBig, ↓reduceIte]
      rw [viewOctets, bind_ok, viewSections, bind_ok]
      have hc : (decide (Slice.len sections < 2#usize) ||
          decide (Slice.len sections > 65536#usize)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; scalar_tac
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hnb : need.val ≤ Usize.max := by scalar_tac
      generalize hP : (sections.length - 1) * 2 * responder.names.NAME_MAX.val = P at sum
      obtain ⟨r1, hr1, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := Slice.len sections) (y := 1#usize) (by scalar_tac))
      have vr1 := sub_val hr1
      rw [hr1, bind_ok]
      obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.mul_spec (x := r1) (y := 2#usize) (by scalar_tac))
      have vi := mul_val hi
      rw [hi, bind_ok]
      have hp : i.val * responder.names.NAME_MAX.val = P := by
        rw [← hP, vi, vr1]; simp only [Slice.len_val]; rfl
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.mul_spec (x := i) (y := responder.names.NAME_MAX)
        (by rw [hp]; scalar_tac))
      have vi1 := mul_val hi1
      rw [hi1, bind_ok]
      obtain ⟨i2, hi2, -⟩ := ok_of_spec (UScalar.add_spec (x := Slice.len octets) (y := i1)
        (by rw [vi1, hp]; scalar_tac))
      have vi2 := (add_iff _ _ _).mp hi2
      rw [hi2, bind_ok, stageFixed, bind_ok,
        (add_iff i2 fixed need).mpr (by rw [vi2, vi1, hp]; scalar_tac), bind_ok, viewStage, bind_ok,
        checked, bind_ok]
      simp [show ¬ (Slice.len stage < need) by scalar_tac, fresh]
      cases s
      cases fields
      simp_all

end

end DnsEffect.Responder
