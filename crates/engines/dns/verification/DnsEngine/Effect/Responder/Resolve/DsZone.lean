import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::ds_zone`, the one place proofs read it

The zone a query of `qtype` for the name at `at` is answered from, when zone
`best` is the closest held: for a DS query at `best`'s origin, the first
other zone held here of `best`'s class that delegates the name (a cut whose
NS owner is the name, `cut_of` and `at_cut`), which holds the DS RRset (RFC
4035 3.1.4.1); otherwise `best`. The translation hands the loop the
server's fields one by one; `Walk` reads the server whole. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace DsZone

/-- Whether zone `outer`, of class `cls`, delegates the name at `at_` (the
stage read as `st`). -/
inductive Delegates (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (at_ : Usize) (st : Slice U8) (cls : Std.U16) (outer : Usize) : Bool → Prop
  | otherClass {zr : responder.ZoneRow}
      (zone : responder.store.Server.zone MI s outer = ok zr) (otherClass : zr.class ≠ cls) :
      Delegates MI s at_ st cls outer false
  | noCut {zr : responder.ZoneRow}
      (zone : responder.store.Server.zone MI s outer = ok zr) (sameClass : zr.class = cls)
      (cutOf : responder.store.Server.cut_of MI s outer st at_ = ok none) :
      Delegates MI s at_ st cls outer false
  | cut {zr : responder.ZoneRow} {c : Usize} {b : Bool}
      (zone : responder.store.Server.zone MI s outer = ok zr) (sameClass : zr.class = cls)
      (cutOf : responder.store.Server.cut_of MI s outer st at_ = ok (some c))
      (atCut : responder.resolve.Server.at_cut MI s c at_ = ok b) :
      Delegates MI s at_ st cls outer b

/-- The walk over the zones from `outer`. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (best at_ : Usize) (st : Slice U8) (cls : Std.U16) : Usize → Usize → Prop
  | done {outer : Usize} (past : s.zones_len.val ≤ outer.val) : Walk MI s best at_ st cls outer best
  | self {outer outer1 z : Usize} (lt : outer.val < s.zones_len.val) (isBest : outer = best)
      (step : outer1.val = outer.val + 1) (rest : Walk MI s best at_ st cls outer1 z) :
      Walk MI s best at_ st cls outer z
  | other {outer outer1 z : Usize} (lt : outer.val < s.zones_len.val) (notBest : outer ≠ best)
      (del : Delegates MI s at_ st cls outer false)
      (step : outer1.val = outer.val + 1) (rest : Walk MI s best at_ st cls outer1 z) :
      Walk MI s best at_ st cls outer z
  | found {outer : Usize} (lt : outer.val < s.zones_len.val) (notBest : outer ≠ best)
      (del : Delegates MI s at_ st cls outer true) :
      Walk MI s best at_ st cls outer outer

/-- What a run of `ds_zone` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (best : Usize) (qtype : Std.U16) (at_ : Usize) : Usize → Prop
  | notDs (notDs : qtype ≠ responder.store.DS) : Run MI s best qtype at_ best
  | notOrigin {st o : Slice U8} {child : responder.ZoneRow} (isDs : qtype = responder.store.DS)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (zone : responder.store.Server.zone MI s best = ok child)
      (octets : responder.store.Server.octets MI s = ok o)
      (origin : zones.same_name o child.origin st at_ = ok false) :
      Run MI s best qtype at_ best
  | walked {st o : Slice U8} {child : responder.ZoneRow} {z : Usize}
      (isDs : qtype = responder.store.DS)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (zone : responder.store.Server.zone MI s best = ok child)
      (octets : responder.store.Server.octets MI s = ok o)
      (origin : zones.same_name o child.origin st at_ = ok true)
      (walk : Walk MI s best at_ st child.class 0#usize z) :
      Run MI s best qtype at_ z

variable {MI : responder.Memory M Z R B O S X}

theorem of_walk {s : responder.Server M Z R B O S X} {best at_ : Usize} {st : Slice U8} {cls : Std.U16}
    {outer z : Usize} (walk : Walk MI s best at_ st cls outer z) :
    responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
      s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
      s.arenas.sections s.scratch best at_ st cls outer = ok z := by
  induction walk with
  | @done outer past =>
    unfold responder.resolve.Server.ds_zone_loop
    have : ¬ outer < s.zones_len := by scalar_tac
    simp only [this, ↓reduceIte]
  | @self outer outer1 z lt isBest step rest ih =>
    unfold responder.resolve.Server.ds_zone_loop
    have : outer < s.zones_len := by scalar_tac
    have hb : (outer != best) = false := by simp [isBest]
    simp only [this, ↓reduceIte, hb, Bool.false_eq_true]
    rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @other outer outer1 z lt notBest del step rest ih =>
    unfold responder.resolve.Server.ds_zone_loop
    have : outer < s.zones_len := by scalar_tac
    have hb : (outer != best) = true := by simp [notBest]
    simp only [this, ↓reduceIte, hb]
    cases del with
    | otherClass zone otherClass =>
      rw [zone, bind_ok]
      simp only [eq_false otherClass, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    | noCut zone sameClass cutOf =>
      rw [zone, bind_ok]
      simp only [eq_true sameClass, ↓reduceIte]
      rw [cutOf, bind_ok]
      simp only []
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    | cut zone sameClass cutOf atCut =>
      rw [zone, bind_ok]
      simp only [eq_true sameClass, ↓reduceIte]
      rw [cutOf, bind_ok]
      simp only []
      rw [atCut, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @found outer lt notBest del =>
    unfold responder.resolve.Server.ds_zone_loop
    have : outer < s.zones_len := by scalar_tac
    have hb : (outer != best) = true := by simp [notBest]
    simp only [this, ↓reduceIte, hb]
    cases del with
    | cut zone sameClass cutOf atCut =>
      rw [zone, bind_ok]
      simp only [eq_true sameClass, ↓reduceIte]
      rw [cutOf, bind_ok]
      simp only []
      rw [atCut, bind_ok]
      simp only [↓reduceIte]

theorem to_walk {s : responder.Server M Z R B O S X} {best at_ : Usize} {st : Slice U8} {cls : Std.U16}
    {outer z : Usize}
    (h : responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
      s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
      s.arenas.sections s.scratch best at_ st cls outer = ok z) :
    Walk MI s best at_ st cls outer z := by
  unfold responder.resolve.Server.ds_zone_loop at h
  split at h
  · rename_i lt
    have lt' : outer.val < s.zones_len.val := by scalar_tac
    by_cases isBest : outer = best
    · have hb : (outer != best) = false := by simp [isBest]
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨outer1, ho1, h⟩ := bind_inv h
      have step : outer1.val = outer.val + 1 := by have := add_val ho1; simpa using this
      exact .self lt' isBest step (to_walk h)
    · have hb : (outer != best) = true := by simp [isBest]
      simp only [hb, ↓reduceIte] at h
      obtain ⟨zr, hzone, h⟩ := bind_inv h
      have zone : responder.store.Server.zone MI s outer = ok zr := hzone
      by_cases sameClass : zr.class = cls
      · simp only [eq_true sameClass, ↓reduceIte] at h
        obtain ⟨o, hcut, h⟩ := bind_inv h
        have cutOf : responder.store.Server.cut_of MI s outer st at_ = ok o := hcut
        cases o with
        | none =>
          simp only at h
          obtain ⟨outer1, ho1, h⟩ := bind_inv h
          have step : outer1.val = outer.val + 1 := by have := add_val ho1; simpa using this
          exact .other lt' isBest (.noCut zone sameClass cutOf) step (to_walk h)
        | some c =>
          simp only at h
          obtain ⟨b, hat, h⟩ := bind_inv h
          have atCut : responder.resolve.Server.at_cut MI s c at_ = ok b := hat
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨outer1, ho1, h⟩ := bind_inv h
            have step : outer1.val = outer.val + 1 := by have := add_val ho1; simpa using this
            exact .other lt' isBest (.cut zone sameClass cutOf atCut) step (to_walk h)
          · simp only [↓reduceIte] at h
            rw [← DnsEffect.Lib.ok_inj h]
            exact .found lt' isBest (.cut zone sameClass cutOf atCut)
      · simp only [eq_false sameClass, ↓reduceIte] at h
        obtain ⟨outer1, ho1, h⟩ := bind_inv h
        have step : outer1.val = outer.val + 1 := by have := add_val ho1; simpa using this
        exact .other lt' isBest (.otherClass zone sameClass) step (to_walk h)
  · rename_i ge
    rw [← DnsEffect.Lib.ok_inj h]; exact .done (by scalar_tac)
termination_by Usize.max + 1 - outer.val
decreasing_by all_goals (have := add_val ho1; have := outer1.hBounds; simp at this; scalar_tac)

theorem of_run {s : responder.Server M Z R B O S X} {best : Usize} {qtype : Std.U16} {at_ z : Usize}
    (run : Run MI s best qtype at_ z) : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z := by
  unfold responder.resolve.Server.ds_zone
  cases run with
  | notDs notDs =>
    have hb : (qtype != responder.store.DS) = true := by simp [notDs]
    simp only [hb, ↓reduceIte]
  | notOrigin isDs view zone octets origin =>
    have hb : (qtype != responder.store.DS) = false := by simp [isDs]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, view, zone, octets, origin, bind_ok]
  | walked isDs view zone octets origin walk =>
    have hb : (qtype != responder.store.DS) = false := by simp [isDs]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, view, zone, octets, origin, bind_ok]
    exact of_walk walk

theorem to_run {s : responder.Server M Z R B O S X} {best : Usize} {qtype : Std.U16} {at_ z : Usize}
    (h : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z) : Run MI s best qtype at_ z := by
  unfold responder.resolve.Server.ds_zone at h
  by_cases isDs : qtype = responder.store.DS
  · have hb : (qtype != responder.store.DS) = false := by simp [isDs]
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨st, view, h⟩ := bind_inv h
    obtain ⟨child, zone, h⟩ := bind_inv h
    obtain ⟨o, octets, h⟩ := bind_inv h
    obtain ⟨b, origin, h⟩ := bind_inv h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← DnsEffect.Lib.ok_inj h]; exact .notOrigin isDs view zone octets origin
    · simp only [↓reduceIte] at h
      exact .walked isDs view zone octets origin (to_walk h)
  · have hb : (qtype != responder.store.DS) = true := by simp [isDs]
    simp only [hb, ↓reduceIte] at h
    rw [← DnsEffect.Lib.ok_inj h]; exact .notDs isDs

end DsZone

/-- The effect lemma of `ds_zone`. -/
theorem ds_zone_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (best : Usize) (qtype : Std.U16) (at_ z : Usize) :
    responder.resolve.Server.ds_zone MI s best qtype at_ = ok z ↔ DsZone.Run MI s best qtype at_ z :=
  ⟨DsZone.to_run, DsZone.of_run⟩

end DnsEffect.Responder.Resolve
