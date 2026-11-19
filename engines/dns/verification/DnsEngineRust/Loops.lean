import FictionetEngineDns
import Queue

/-! # The table loops of the translated DNS engine

`table.any` and `table.remove` are generic over the row test, so each is
proved once here, for every test that returns a pure Boolean
(`any_spec`, `remove_spec`). `drop_where_spec` is a queue's
filter. Every theorem is about the Aeneas translation of
`engines/dns/src`, for every input. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

theorem array_length {α : Type} {n : Usize} (v : Array α n) : v.val.length = n.val := v.property

theorem index_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize v i = ok (v.val[i.val]'(by rw [array_length]; exact h)) := by
  have hl : i.val < v.val.length := by rw [array_length]; exact h
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

theorem update_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    Array.update v i x = ok (v.set i x) := by
  have hl : i.val < v.val.length := by rw [array_length]; exact h
  simp [Array.update, List.getElem?_eq_getElem hl]
  rfl

theorem add_one_ok (x : Usize) (h : x.val + 1 ≤ Usize.max) :
    ∃ y : Usize, x + 1#usize = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨y, hy, hv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := x) (y := 1#usize) (by scalar_tac))
  exact ⟨y, hy, by simpa using hv⟩

/-- Taking `kept + 1` octets of an array set at `kept` appends the new row. -/
theorem take_set_succ {α : Type} (l : List α) (k : Nat) (x : α) (hk : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl k), List.getElem?_set_self hk]
  rfl

/-! ## `any` -/

theorem any_loop_spec {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (rows : Array T N)
    (count : Usize) (hc : count.val ≤ N.val) :
    ∀ (n : Nat) (at' : Usize), count.val - at'.val = n → at'.val ≤ count.val →
      table.any_loop inst rows count test at' =
        ok (((rows.val.take count.val).drop at'.val).any p) := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have he : at'.val = count.val := by omega
    have hnot : ¬ at' < count := by scalar_tac
    rw [table.any_loop]
    simp only [hnot, ↓reduceIte]
    have : (rows.val.take count.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le
      simp [he]
    rw [this]
    rfl
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < count := by scalar_tac
    have hN : at' < N := by scalar_tac
    have hNv : at'.val < N.val := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hlen : at'.val < (rows.val.take count.val).length := by
      simp; omega
    have hdrop : (rows.val.take count.val).drop at'.val =
        rows.val[at'.val]'(by rw [array_length]; exact hNv) ::
          (rows.val.take count.val).drop at1.val := by
      rw [List.drop_eq_getElem_cons hlen, hv]
      simp
    rw [table.any_loop]
    simp only [hlt, hN, ↓reduceIte, index_ok rows at' hNv, bind_ok, hp, hdrop, List.any_cons]
    cases hpx : p (rows.val[at'.val]'(by rw [array_length]; exact hNv)) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, Bool.false_or]
      exact ih at1 (by omega) (by omega)

theorem any_spec {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (rows : Array T N)
    (count : Usize) (hc : count.val ≤ N.val) :
    table.any inst rows count test = ok ((rows.val.take count.val).any p) := by
  have := any_loop_spec inst test p hp rows count hc (count.val - 0) 0#usize (by simp) (by simp)
  simpa using this

/-! ## `remove` -/

theorem remove_loop_spec {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (count : Usize)
    (hc : count.val ≤ N.val) :
    ∀ (n : Nat) (rows : Array T N) (kept at' : Usize), count.val - at'.val = n →
      kept.val ≤ at'.val → at'.val ≤ count.val →
      ∃ (k : Usize) (rows' : Array T N), table.remove_loop inst rows count test kept at' = ok (k, rows') ∧
        k.val ≤ count.val ∧
        rows'.val.take k.val =
          rows.val.take kept.val ++ ((rows.val.take count.val).drop at'.val).filter (fun x => !p x) := by
  intro n
  induction n with
  | zero =>
    intro rows kept at' hn hk hle
    have he : at'.val = count.val := by omega
    have hnot : ¬ at' < count := by scalar_tac
    refine ⟨kept, rows, ?_, by omega, ?_⟩
    · rw [table.remove_loop]; simp [hnot]
    · have : (rows.val.take count.val).drop at'.val = [] := by
        apply List.drop_eq_nil_of_le; simp [he]
      simp [this]
  | succ n ih =>
    intro rows kept at' hn hk hle
    have hlt : at' < count := by scalar_tac
    have hN : at' < N := by scalar_tac
    have hNv : at'.val < N.val := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hlen : at'.val < (rows.val.take count.val).length := by
      simp; omega
    let row := rows.val[at'.val]'(by rw [array_length]; exact hNv)
    have hdrop : (rows.val.take count.val).drop at'.val =
        row :: (rows.val.take count.val).drop at1.val := by
      rw [List.drop_eq_getElem_cons hlen, hv]
      simp [row]
    rw [table.remove_loop]
    simp only [hlt, hN, ↓reduceIte, index_ok rows at' hNv, bind_ok, hp]
    cases hpx : p row with
    | true =>
      simp only [↓reduceIte, hadd, bind_ok]
      obtain ⟨k, rows', run, hk', ht⟩ := ih rows kept at1 (by omega) (by omega) (by omega)
      refine ⟨k, rows', run, hk', ?_⟩
      rw [ht, hdrop]
      simp [hpx]
    | false =>
      have hkN : kept.val < N.val := by omega
      obtain ⟨kept1, hadd2, hv2⟩ := add_one_ok kept (by scalar_tac)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [update_ok _ _ _ hkN]
      simp only [bind_ok, hadd2, hadd]
      obtain ⟨k, rows', run, hk', ht⟩ :=
        ih (rows.set kept row) kept1 at1 (by omega) (by omega) (by omega)
      refine ⟨k, rows', run, hk', ?_⟩
      rw [ht, hv2, Array.set_val_eq,
        take_set_succ rows.val kept.val row (by rw [array_length]; exact hkN), hdrop]
      have hsame : ((rows.val.set kept.val row).take count.val).drop at1.val =
          (rows.val.take count.val).drop at1.val := by
        rw [List.take_set, List.drop_set_of_lt (by omega)]
      rw [hsame]
      simp [hpx]

theorem remove_spec {T K : Type} {N : Usize} (copy : core.marker.Copy T)
    (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (rows : Array T N)
    (count : Usize) (hc : count.val ≤ N.val) :
    ∃ (k : Usize) (rows' : Array T N), table.remove copy inst rows count test = ok (k, rows') ∧
      k.val ≤ count.val ∧
      rows'.val.take k.val = (rows.val.take count.val).filter (fun x => !p x) := by
  obtain ⟨k, rows', run, hk, ht⟩ :=
    remove_loop_spec inst test p hp count hc (count.val - 0) rows 0#usize 0#usize
      (by simp) (by simp) (by simp)
  exact ⟨k, rows', run, hk, by simpa using ht⟩

/-! ## Queues (the outputs and the held questions) -/

theorem drop_where_loop_spec {T K : Type} {Q : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool)
    (hp : ∀ o, inst.test test o = ok (p o)) :
    ∀ rest kept (q : fictionet_core.queue.Queue T Q) (left : Usize),
      QueueProofs.Holds q (rest ++ kept) → left.val = rest.length →
      ∃ q', table.drop_where_loop inst q test left = ok q' ∧
        QueueProofs.Holds q' (kept ++ rest.filter (fun o => !p o)) := by
  intro rest
  induction rest with
  | nil =>
    intro kept q left holds value
    have zero : left = 0#usize := by scalar_tac
    subst zero
    refine ⟨q, ?_, by simpa using holds⟩
    rw [table.drop_where_loop]
    simp
  | cons item rest ih =>
    intro kept q left holds value
    have positive : left > 0#usize := by scalar_tac
    obtain ⟨q1, pop, q1holds⟩ := QueueProofs.pop_spec q (item :: rest ++ kept) holds
    change fictionet_core.queue.Queue.pop q = ok (some item, q1) at pop
    change QueueProofs.Holds q1 (rest ++ kept) at q1holds
    obtain ⟨left1, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have leftValue : left1.val = rest.length := by
      have one : (1#usize).val = 1 := rfl
      rw [one] at subValue
      simp at value
      omega
    rw [table.drop_where_loop]
    cases hit : p item with
    | true =>
      obtain ⟨q', run, held⟩ := ih kept q1 left1 q1holds leftValue
      refine ⟨q', ?_, by simpa [hit] using held⟩
      simp [positive, pop, hp, hit, sub, run]
    | false =>
      obtain ⟨result, q2, push, pushed⟩ := QueueProofs.push_spec q1 (rest ++ kept) q1holds item
      rcases pushed with success | full
      · obtain ⟨_, _, q2holds⟩ := success
        have arranged : rest ++ (kept ++ [item]) = (rest ++ kept) ++ [item] := by simp
        rw [← arranged] at q2holds
        obtain ⟨q', run, held⟩ := ih (kept ++ [item]) q2 left1 q2holds leftValue
        refine ⟨q', ?_, by simpa [hit] using held⟩
        simp [positive, pop, hp, hit, sub, push, run]
      · have bound := holds.2.1
        simp only [List.length_cons, List.length_append] at bound full
        omega

/-- `drop_where` keeps the queued items the test does not pick, in
order. -/
theorem drop_where_spec {T K : Type} {Q : Usize} (inst : table.Test K T)
    (test : K) (q : fictionet_core.queue.Queue T Q)
    (p : T → Bool) (hp : ∀ o, inst.test test o = ok (p o)) (xs : List T)
    (holds : QueueProofs.Holds q xs) :
    ∃ q', table.drop_where inst q test = ok q' ∧
      QueueProofs.Holds q' (xs.filter (fun o => !p o)) := by
  obtain ⟨n, hlen, hn⟩ := QueueProofs.len_spec q xs holds
  obtain ⟨q', run, held⟩ := drop_where_loop_spec inst test p hp xs [] q n
    (by simpa using holds) hn
  refine ⟨q', ?_, by simpa using held⟩
  simp only [table.drop_where]
  rw [show fictionet_core.queue.Queue.impl.len q = ok n from hlen]
  simp [run]

/-- The items `take_where`'s loop leaves after `rest`: all of them once an
item is taken, else all but the first one the test picks. -/
def takeRest {T : Type} (p : T → Bool) : Option T → List T → List T
  | some _, rest => rest
  | none, rest => rest.eraseP p

theorem take_where_loop_spec {T K : Type} {Q : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ o, inst.test test o = ok (p o)) :
    ∀ rest kept (taken : Option T) (q : fictionet_core.queue.Queue T Q) (left : Usize),
      QueueProofs.Holds q (rest ++ kept) → left.val = rest.length →
      ∃ q', table.take_where_loop inst q test taken left = ok (taken.or (rest.find? p), q') ∧
        QueueProofs.Holds q' (kept ++ takeRest p taken rest) := by
  intro rest
  induction rest with
  | nil =>
    intro kept taken q left holds value
    have zero : left = 0#usize := by scalar_tac
    subst zero
    refine ⟨q, ?_, ?_⟩
    · rw [table.take_where_loop]
      cases taken <;> simp
    · cases taken <;> simpa [takeRest] using holds
  | cons item rest ih =>
    intro kept taken q left holds value
    have positive : left > 0#usize := by scalar_tac
    obtain ⟨q1, pop, q1holds⟩ := QueueProofs.pop_spec q (item :: rest ++ kept) holds
    change fictionet_core.queue.Queue.pop q = ok (some item, q1) at pop
    change QueueProofs.Holds q1 (rest ++ kept) at q1holds
    obtain ⟨left1, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have leftValue : left1.val = rest.length := by
      have one : (1#usize).val = 1 := rfl
      rw [one] at subValue
      simp at value
      omega
    have bound := holds.2.1
    simp only [List.length_cons, List.length_append] at bound
    have arranged : rest ++ (kept ++ [item]) = (rest ++ kept) ++ [item] := by simp
    rw [table.take_where_loop]
    cases taken with
    | some first =>
      obtain ⟨result, q2, push, pushed⟩ := QueueProofs.push_spec q1 (rest ++ kept) q1holds item
      rcases pushed with success | full
      · obtain ⟨_, _, q2holds⟩ := success
        rw [← arranged] at q2holds
        obtain ⟨q', run, held⟩ := ih (kept ++ [item]) (some first) q2 left1 q2holds leftValue
        refine ⟨q', ?_, by simpa [takeRest] using held⟩
        simp [positive, pop, table.keep_or_take, push, sub, run]
      · simp only [List.length_append] at full
        omega
    | none =>
      cases hit : p item with
      | true =>
        obtain ⟨q', run, held⟩ := ih kept (some item) q1 left1 q1holds leftValue
        refine ⟨q', ?_, by simpa [takeRest, List.eraseP_cons, hit] using held⟩
        simp [positive, pop, table.keep_or_take, hp, hit, sub, run]
      | false =>
        obtain ⟨result, q2, push, pushed⟩ := QueueProofs.push_spec q1 (rest ++ kept) q1holds item
        rcases pushed with success | full
        · obtain ⟨_, _, q2holds⟩ := success
          rw [← arranged] at q2holds
          obtain ⟨q', run, held⟩ := ih (kept ++ [item]) none q2 left1 q2holds leftValue
          refine ⟨q', ?_, by simpa [takeRest, List.eraseP_cons, hit] using held⟩
          simp [positive, pop, table.keep_or_take, hp, hit, push, sub, run]
        · simp only [List.length_append] at full
          omega

/-- `take_where` takes out the first queued item the test picks, if any,
and the queue holds the others in order. -/
theorem take_where_spec {T K : Type} {Q : Usize} (inst : table.Test K T)
    (test : K) (q : fictionet_core.queue.Queue T Q)
    (p : T → Bool) (hp : ∀ o, inst.test test o = ok (p o)) (xs : List T)
    (holds : QueueProofs.Holds q xs) :
    ∃ q', table.take_where inst q test = ok (xs.find? p, q') ∧
      QueueProofs.Holds q' (xs.eraseP p) := by
  obtain ⟨n, hlen, hn⟩ := QueueProofs.len_spec q xs holds
  obtain ⟨q', run, held⟩ := take_where_loop_spec inst test p hp xs [] none q n
    (by simpa using holds) hn
  refine ⟨q', ?_, by simpa [takeRest] using held⟩
  simp only [table.take_where]
  rw [show fictionet_core.queue.Queue.impl.len q = ok n from hlen]
  simpa using run

theorem queue_any_loop_spec {T K : Type} {Q : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ o, inst.test test o = ok (p o)) :
    ∀ rest kept (q : fictionet_core.queue.Queue T Q) (found : Bool) (left : Usize),
      QueueProofs.Holds q (rest ++ kept) → left.val = rest.length →
      ∃ q', table.queue_any_loop inst q test found left = ok (found || rest.any p, q') ∧
        QueueProofs.Holds q' (kept ++ rest) := by
  intro rest
  induction rest with
  | nil =>
    intro kept q found left holds value
    have zero : left = 0#usize := by scalar_tac
    subst zero
    refine ⟨q, ?_, by simpa using holds⟩
    rw [table.queue_any_loop]
    simp
  | cons item rest ih =>
    intro kept q found left holds value
    have positive : left > 0#usize := by scalar_tac
    obtain ⟨q1, pop, q1holds⟩ := QueueProofs.pop_spec q (item :: rest ++ kept) holds
    change fictionet_core.queue.Queue.pop q = ok (some item, q1) at pop
    change QueueProofs.Holds q1 (rest ++ kept) at q1holds
    obtain ⟨left1, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have leftValue : left1.val = rest.length := by
      have one : (1#usize).val = 1 := rfl
      rw [one] at subValue
      simp at value
      omega
    obtain ⟨result, q2, push, pushed⟩ := QueueProofs.push_spec q1 (rest ++ kept) q1holds item
    rcases pushed with success | full
    · obtain ⟨_, _, q2holds⟩ := success
      have arranged : rest ++ (kept ++ [item]) = (rest ++ kept) ++ [item] := by simp
      rw [← arranged] at q2holds
      obtain ⟨q', run, held⟩ := ih (kept ++ [item]) q2 (found || p item) left1 q2holds leftValue
      refine ⟨q', ?_, by simpa using held⟩
      rw [table.queue_any_loop]
      simp [positive, pop, hp, push, sub, run, Bool.or_assoc]
    · have bound := holds.2.1
      simp only [List.length_cons, List.length_append] at bound full
      omega

/-- `queue_any` reports whether a queued item passes the test, and the
queue holds the same items in the same order. -/
theorem queue_any_spec {T K : Type} {Q : Usize} (inst : table.Test K T)
    (test : K) (q : fictionet_core.queue.Queue T Q)
    (p : T → Bool) (hp : ∀ o, inst.test test o = ok (p o)) (xs : List T)
    (holds : QueueProofs.Holds q xs) :
    ∃ q', table.queue_any inst q test = ok (xs.any p, q') ∧
      QueueProofs.Holds q' xs := by
  obtain ⟨n, hlen, hn⟩ := QueueProofs.len_spec q xs holds
  obtain ⟨q', run, held⟩ := queue_any_loop_spec inst test p hp xs [] q false n
    (by simpa using holds) hn
  refine ⟨q', ?_, by simpa using held⟩
  simp only [table.queue_any]
  rw [show fictionet_core.queue.Queue.impl.len q = ok n from hlen]
  simp [run]



end DnsEngineRust
