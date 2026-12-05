import DhcpEngine.Effect.Server.Select.Pick
import DhcpEngine.Effect.Server.Config.Octets
import DhcpEngine.Effect.Server.Table.SameOctets

/-! # `select::class_pick`, the one place proofs read it

`class_pick config request joined code`: nothing without a vendor class in
the request; else the first class parameter of `code` whose class is the
request's (`Octets::value`), by an exact match of the octets
(`octets`, `same_octets`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerPicks DhcpServerReplyCfg

set_option autoImplicit false

namespace DhcpServerSelect

theorem class_pick_loop_eq (vals : Slice U8) (s : Slice server.config.ClassParam) (code : U8)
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

/-- `class_pick` without a vendor class in the request: nothing. -/
theorem class_pick_absent (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (code : U8) (h : r.class.present = false) :
    server.select.class_pick c r j code = ok .Nothing := by
  unfold server.select.class_pick
  simp [h]

/-- `class_pick` with the request's vendor class `cv`: the first class
parameter of `code` for it. -/
theorem class_pick_present (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (code : U8) (cv : Slice U8) (hin : ∀ x ∈ c.classes.val, SpanIn c.values x.class)
    (h : r.class.present = true) (hv : server.request.Octets.value r.class j = ok cv) :
    server.select.class_pick c r j code =
      ok (firstPick c.classes.val
        (fun x => x.code == code && decide (spanList c.values.val x.class = cv.val)) (·.value)) := by
  unfold server.select.class_pick
  simp only [h, ↓reduceIte, hv, bind_ok]
  rw [class_pick_loop_eq c.values c.classes code cv hin _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerSelect
