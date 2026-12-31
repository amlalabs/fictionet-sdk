import DhcpEngine.Lemmas.Server.Select.Pick
import DhcpEngine.Effect.Server.Config.Octets
import DhcpEngine.Effect.Server.Table.SameOctets

/-! # `select::class_pick`, the one place proofs read it

`class_pick config request joined code`: nothing without a vendor class in
the request; else the first class parameter of `code` whose class is the
request's (`Octets::value`), by an exact match of the octets
(`octets`, `same_octets`).

Form: branching (two outcomes). `ClassPickRun` has one constructor per
outcome and `class_pick_effect` is the iff; `class_pick_absent` and
`class_pick_present` build a run. `class_pick_loop_eq` is the equation lemma
of its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerPicks DhcpServerReplyCfg

set_option autoImplicit false

namespace DhcpServerSelect

theorem class_pick_loop_eq (vals : Slice U8) (s : Slice server.config.ClassParamRow) (code : U8)
    (cv : Slice U8) (hin : ∀ r ∈ s.val, SpanIn vals r.class) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.class_pick_loop vals s code cv i =
        ok (firstPick (s.val.drop i.val)
          (fun r => r.code == code && decide (spanList vals.val r.class = cv.val))
          (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    have hn' : ¬ i < Slice.len s := fun h => by have := (len_lt s i).1 h; omega
    rw [server.select.class_pick_loop]
    simp only [hn', ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.class_pick_loop]
    simp only [(len_lt s i).2 hi, ↓reduceIte, index_ok s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    obtain ⟨i3, hi3, hi3v⟩ := next i (by have := s.property; omega)
    have hrest : server.select.class_pick_loop vals s code cv i3 =
        ok (firstPick (s.val.drop (i.val + 1))
          (fun r => r.code == code && decide (spanList vals.val r.class = cv.val))
          (·.value)) := by
      rw [ih i3 (by omega) (by omega), hi3v]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨cs, hcs, hcsv⟩ := octets_eq vals s.val[i.val].class (hin _ (List.getElem_mem hi))
      simp only [hc, ↓reduceIte, hcs, bind_ok, same_octets_eq, beq_self_eq_true, Bool.true_and]
      have hcsv' : cs.val = spanList vals.val s.val[i.val].class := hcsv
      rw [hcsv']
      by_cases he : spanList vals.val s.val[i.val].class = cv.val
      · simp [he]
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hi3, bind_ok, hrest]
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, hf, Bool.false_and, Bool.false_eq_true]
      rw [hi3, bind_ok, hrest]

/-- A run of `class_pick`, one constructor per outcome. -/
inductive ClassPickRun (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (code : U8) : server.select.Pick → Prop
  /-- No vendor class in the request: nothing. -/
  | absent (noClass : r.class.present = false) : ClassPickRun c r j code .Nothing
  /-- The request's vendor class `cv`: the loop's pick from the first class row. -/
  | present {cv : Slice U8} {pk : server.select.Pick} (hasClass : r.class.present = true)
      (value : server.request.Octets.value r.class j = ok cv)
      (scan : server.select.class_pick_loop c.values c.classes code cv 0#usize = ok pk) :
      ClassPickRun c r j code pk

/-- The effect lemma of `select::class_pick`. -/
theorem class_pick_effect (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (code : U8) (pk : server.select.Pick) :
    server.select.class_pick c r j code = ok pk ↔ ClassPickRun c r j code pk := by
  unfold server.select.class_pick
  constructor
  · intro h
    cases hp : r.class.present with
    | false => simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; cases ok_inj h; exact .absent hp
    | true =>
      simp only [hp, ↓reduceIte] at h
      obtain ⟨cv, hv, h⟩ := bind_ok_iff.1 h
      exact .present hp hv h
  · intro hr
    cases hr with
    | absent hp => simp [hp]
    | present hp hv hl => simp only [hp, ↓reduceIte, hv, bind_ok, hl]

/-- `class_pick` without a vendor class in the request: nothing. -/
theorem class_pick_absent (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (code : U8) (h : r.class.present = false) :
    server.select.class_pick c r j code = ok .Nothing :=
  (class_pick_effect c r j code _).mpr (.absent h)

/-- `class_pick` with the request's vendor class `cv`: the first class
parameter of `code` for it. -/
theorem class_pick_present (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (code : U8) (cv : Slice U8) (hin : ∀ x ∈ c.classes.val, SpanIn c.values x.class)
    (h : r.class.present = true) (hv : server.request.Octets.value r.class j = ok cv) :
    server.select.class_pick c r j code =
      ok (firstPick c.classes.val
        (fun x => x.code == code && decide (spanList c.values.val x.class = cv.val)) (·.value)) :=
            by
  refine (class_pick_effect c r j code _).mpr (.present h hv ?_)
  rw [class_pick_loop_eq c.values c.classes code cv hin _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerSelect
