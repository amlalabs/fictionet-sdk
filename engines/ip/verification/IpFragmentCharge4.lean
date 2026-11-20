import IpFragmentPlan4
import IpRustTick
import FictionetEngineIp.Groups.send_Ip_transmit_fragments_loop0

namespace IpSpec

/-- The newest `n` of the old rows and a send's packets: what goes is the
oldest old rows first, then the send's own first packets. -/
theorem keepNewest_split {α : Type} (n : Nat) (ys ps : List α) (hy : ys.length ≤ n) :
    keepNewest n (ys ++ ps) =
      ys.drop (min (ys.length + ps.length - n) ys.length) ++
        ps.drop (ys.length + ps.length - n - min (ys.length + ps.length - n) ys.length) := by
  by_cases bound : ys.length ≤ n
  swap
  · exact (bound hy).elim
  simp only [keepNewest, List.length_append, List.drop_append]
  congr 1
  · by_cases h : ys.length + ps.length - n ≤ ys.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), List.drop_length,
        List.drop_eq_nil_of_le (by omega)]
  · congr 1
    omega

/-- Keeping the newest `n` before more come is keeping the newest `n` once. -/
theorem keepNewest_append {α : Type} (n : Nat) (xs ps : List α) :
    keepNewest n (keepNewest n xs ++ ps) = keepNewest n (xs ++ ps) := by
  unfold keepNewest
  simp only [List.length_append, List.length_drop, List.drop_append, List.drop_drop]
  congr 1
  · congr 1
    omega
  · congr 1
    omega

end IpSpec

namespace IpRust
open Aeneas Aeneas.Std Result fictionet_engine_ip
open TableProofs (ok_of_spec)
variable {B : Type} (bytes : B → List U8)

private theorem usize_cast64 (n : Usize) : (UScalar.cast .U64 n).val = n.val := by
  have bits : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  have bound := n.hBounds
  have power : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by omega) bits
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]

/-- `dropped`: the held rows and the send's own packets the history drops
when `count` packets come and it keeps the newest `H` (with the history
off, none). -/
theorem dropped_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (ys : List (engine.Sent B)) (h : DequeProofs.Holds s.sent ys)
    (history : Bool) (count : U64) :
    ∃ d : send.Dropped, send.Ip.dropped inst s history count = ok d ∧
      d.old.val = min (if history then ys.length + count.val - H.val else 0) ys.length ∧
      d.new.val = (if history then ys.length + count.val - H.val else 0) - d.old.val := by
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.sent ys h
  have yH : ys.length ≤ H.val := h.2.1
  obtain ⟨free, hfree, hfreev⟩ := ok_of_spec (U64.sub_spec (x := UScalar.cast .U64 H)
    (y := UScalar.cast .U64 n) (by rw [usize_cast64, usize_cast64, hnv]; exact yH))
  have fv : free.val = H.val - ys.length := by rw [hfreev.1, usize_cast64, usize_cast64, hnv]
  have removed : ∃ r : U64,
      (if (history && decide (count > free)) = true then count - free else ok 0#u64) = ok r ∧
      r.val = if history then ys.length + count.val - H.val else 0 := by
    cases history
    · exact ⟨0#u64, by simp, rfl⟩
    · by_cases gt : free.val < count.val
      · obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := count) (y := free) (by omega))
        refine ⟨r, ?_, ?_⟩
        · simp [UScalar.lt_equiv, gt, hr]
        · simp only [↓reduceIte]; rw [hrv.1, fv]; omega
      · refine ⟨0#u64, ?_, ?_⟩
        · simp [UScalar.lt_equiv, gt]
        · simp only [↓reduceIte]; simp; omega
  obtain ⟨r, hr, hrv⟩ := removed
  let old := if r < UScalar.cast .U64 n then r else UScalar.cast .U64 n
  have ov : old.val = min r.val ys.length := by
    dsimp only [old]
    split <;> rename_i hc
    · have := (UScalar.lt_equiv _ _).mp hc
      rw [usize_cast64, hnv] at this
      exact (Nat.min_eq_left (by omega)).symm
    · have hc' : ¬ r.val < ys.length := by
        simpa only [UScalar.lt_equiv, usize_cast64, hnv] using hc
      rw [usize_cast64, hnv, Nat.min_eq_right (by omega)]
  obtain ⟨fresh, hf, hfv⟩ := ok_of_spec (U64.sub_spec (x := r) (y := old) (by rw [ov]; omega))
  refine ⟨{ old := old, new := fresh }, ?_, ?_, ?_⟩
  · unfold send.Ip.dropped
    simp only [hn, lift, bind_ok, hfree, hr]
    have pick : (if r < UScalar.cast .U64 n then ok r else ok (UScalar.cast .U64 n)) =
        ok old := by dsimp [old]; split <;> rfl
    rw [pick, bind_ok, hf, bind_ok]
  · exact ov.trans (by rw [hrv])
  · simpa only [hrv] using hfv.1

private theorem oldest_sent_charges_loop_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (ys : List (engine.Sent B)) (h : DequeProofs.Holds s.sent ys)
    (inside : ∀ p ∈ ys, SentIn bytes p) (n : U64) (hn : n.val ≤ ys.length) :
    ∀ (i : Usize) (total : U64), i.val ≤ n.val →
      total.val + (((ys.take n.val).drop i.val).map
        (fun p => 1 + (sentBytes bytes p).length)).sum < 2 ^ 64 →
      ∃ c, send.Ip.oldest_sent_charges_loop inst s n total i = ok c ∧
        c.val = total.val + (((ys.take n.val).drop i.val).map
          (fun p => 1 + (sentBytes bytes p).length)).sum := by
  intro i total hi small
  induction rem : n.val - i.val using Nat.strong_induction_on generalizing i total with
  | h rem ih =>
    rw [send.Ip.oldest_sent_charges_loop]
    simp only [lift, bind_ok]
    have cmp : (UScalar.cast .U64 i < n) ↔ i.val < n.val := by
      rw [UScalar.lt_equiv, usize_cast64]
    by_cases lt : i.val < n.val
    · have yi : i.val < ys.length := by omega
      have ti : i.val < (ys.take n.val).length := by simp; omega
      have row : (ys.take n.val)[i.val] = ys[i.val] := by simp
      have tail : (ys.take n.val).drop i.val =
          ys[i.val] :: (ys.take n.val).drop (i.val + 1) := by
        rw [← row]
        exact List.drop_eq_getElem_cons ti
      rw [tail] at small ⊢
      simp only [List.map_cons, List.sum_cons] at small ⊢
      obtain ⟨cost, hcost, cv⟩ := sent_storage_spec bytes
        inst.coreconvertAsRefSelfSliceU8Inst ys[i.val] (inside _ (List.getElem_mem yi))
        (by scalar_tac)
      obtain ⟨next, hnext, nv⟩ := add_ok total cost (by omega)
      obtain ⟨j, hj, jv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by have := H.hBounds; have := h.2.1; scalar_tac))
      have jval : j.val = i.val + 1 := by simpa using jv
      obtain ⟨c, hc, cv'⟩ := ih (n.val - j.val) (by omega) j next (by omega)
        (by rw [nv, cv, jval]; omega) rfl
      refine ⟨c, ?_, ?_⟩
      · simp only [cmp, lt, ↓reduceIte, DequeProofs.get_spec _ _ h,
          List.getElem?_eq_getElem yi, bind_ok, hcost, hnext, hj]
        exact hc
      · rw [cv', nv, cv, jval]; omega
    · have eq : i.val = n.val := by omega
      have nil : (ys.take n.val).drop i.val = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      exact ⟨total, by simp only [cmp, lt, ↓reduceIte], by simp [nil]⟩

theorem oldest_sent_charges_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (ys : List (engine.Sent B)) (h : DequeProofs.Holds s.sent ys)
    (inside : ∀ p ∈ ys, SentIn bytes p) (n : U64) (hn : n.val ≤ ys.length)
    (small : ((ys.take n.val).map (fun p => 1 + (sentBytes bytes p).length)).sum < 2 ^ 64) :
    ∃ c, send.Ip.oldest_sent_charges inst s n = ok c ∧
      c.val = ((ys.take n.val).map (fun p => 1 + (sentBytes bytes p).length)).sum := by
  simpa only [send.Ip.oldest_sent_charges, UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add]
    using oldest_sent_charges_loop_spec bytes inst s ys h inside n hn 0#usize 0#u64
      (by simp) (by simpa using small)

/-- A fragment's charge (`fragment_charge`): its transmit queue row and,
when the history keeps it, the prefix a quote covers (`IpSpec.quoteRoom`
of its family). -/
theorem fragment_charge_any (next : fictionet_core.net.header.Address) (wire : U64) (kept ipv6 : Bool)
    (small : wire.val + 1250 < 2 ^ 64) :
    ∃ c, send.fragment_charge next wire kept ipv6 = ok c ∧
      c.val = 1 + (addr next).length + wire.val +
        (if kept then 1 + min wire.val (IpSpec.quoteRoom ipv6) else 0) := by
  obtain ⟨a, ha, av⟩ := octets_addr next
  have al : (addr next).length ≤ 16 := by rw [length_addr]; split <;> omega
  obtain ⟨x, hx, xv⟩ := add_ok 1#u64 a (by simp; omega)
  obtain ⟨row, hr, rv⟩ := add_ok x wire (by simp at xv; omega)
  cases kept
  · refine ⟨row, by simp [send.fragment_charge, ha, hx, hr], ?_⟩
    simp only [rv, xv, av]; simp
  · obtain ⟨y, hy, yv⟩ := add_ok row 1#u64 (by simp; simp at xv; omega)
    let room : U64 := if ipv6 then 1232#u64 else 548#u64
    have roomv : room.val = IpSpec.quoteRoom ipv6 := by
      cases ipv6 <;> rfl
    let w : U64 := if wire < room then wire else room
    have wv : w.val = min wire.val (IpSpec.quoteRoom ipv6) := by
      dsimp only [w]
      split <;> rename_i hc
      · have := (UScalar.lt_equiv _ _).mp hc
        rw [roomv] at this
        exact (Nat.min_eq_left (by omega)).symm
      · have hc' : ¬ wire.val < room.val := fun e => hc ((UScalar.lt_equiv _ _).mpr e)
        rw [roomv] at hc' ⊢
        omega
    have wb : w.val ≤ 1232 := by
      rw [wv]; have : IpSpec.quoteRoom ipv6 ≤ 1232 := by cases ipv6 <;> decide
      omega
    obtain ⟨c, hc, cv⟩ := add_ok y w (by simp at xv yv; omega)
    refine ⟨c, ?_, ?_⟩
    · simp only [send.fragment_charge, ha, hx, hr, bind_ok, ↓reduceIte, hy]
      have pickRoom : (if ipv6 then ok 1232#u64 else ok 548#u64 : Result U64) = ok room := by
        dsimp [room]; split <;> rfl
      have pick : (if wire < room then ok wire else ok room : Result U64) = ok w := by
        dsimp [w]; split <;> rfl
      rw [pickRoom, bind_ok, pick, bind_ok, hc]
    · simp only [cv, yv, rv, xv, av, wv]; simp; omega

/-- An IPv4 fragment's charge (`fragment_charge`, ipv6 false). -/
theorem fragment_charge_spec (next : fictionet_core.net.header.Address) (wire : U64) (kept : Bool)
    (small : wire.val < 2 ^ 32) :
    ∃ c, send.fragment_charge next wire kept false = ok c ∧
      c.val = 1 + (addr next).length + wire.val +
        (if kept then 1 + min wire.val 548 else 0) := by
  exact fragment_charge_any next wire kept false (by omega)

/-- The charge loop of `transmit_fragments` from fragment `k`: the dropped
rows pass through and every fragment `j` from `k` on adds its charge, its
wire length the header of its kind plus its data. -/
theorem transmit_fragments_loop0_spec (next : fictionet_core.net.header.Address) (fe le : Usize) (L F T c : U64)
    (history : Bool) (d : send.Dropped) (fe60 : fe.val ≤ 60) (le60 : le.val ≤ 60)
    (hT : 0 < T.val) (hL : L.val < 2 ^ 32) (hF : F.val < 2 ^ 32) (hT32 : T.val < 2 ^ 32)
    (hc : c.val < 2 ^ 16)
    (starts : ∀ j, j < c.val → IpSpec.planStart F.val T.val j <
      IpSpec.planEnd L.val F.val T.val c.val j ∧ IpSpec.planEnd L.val F.val T.val c.val j ≤ L.val) :
    ∀ (k : U64) (charge : U64), k.val ≤ c.val →
      charge.val + (List.range' k.val (c.val - k.val)).foldr (fun j acc =>
        acc + (1 + (addr next).length + ((if j = 0 then fe.val else le.val) +
          (IpSpec.planEnd L.val F.val T.val c.val j - IpSpec.planStart F.val T.val j)) +
          (if history ∧ d.new.val ≤ j then 1 + min ((if j = 0 then fe.val else le.val) +
            (IpSpec.planEnd L.val F.val T.val c.val j - IpSpec.planStart F.val T.val j)) 548
            else 0))) 0 < 2 ^ 64 →
      ∃ charge', send.Ip.transmit_fragments_loop0 next fe le L F T c history d charge k =
          ok (d, charge') ∧
        charge'.val = charge.val + (List.range' k.val (c.val - k.val)).foldr (fun j acc =>
          acc + (1 + (addr next).length + ((if j = 0 then fe.val else le.val) +
            (IpSpec.planEnd L.val F.val T.val c.val j - IpSpec.planStart F.val T.val j)) +
            (if history ∧ d.new.val ≤ j then 1 + min ((if j = 0 then fe.val else le.val) +
              (IpSpec.planEnd L.val F.val T.val c.val j - IpSpec.planStart F.val T.val j)) 548
              else 0))) 0 := by
  by_cases positive : 0 < T.val
  swap
  · exact (positive hT).elim
  intro k charge hk small
  induction rem : c.val - k.val using Nat.strong_induction_on generalizing k charge with
  | h rem ih =>
    rw [← rem]
    rw [send.Ip.transmit_fragments_loop0]
    have cmp : (k < c) ↔ k.val < c.val := UScalar.lt_equiv _ _
    by_cases lt : k.val < c.val
    · have range : List.range' k.val (c.val - k.val) =
          k.val :: List.range' (k.val + 1) (c.val - (k.val + 1)) := by
        conv_lhs => rw [show c.val - k.val = (c.val - (k.val + 1)) + 1 by omega]
        rw [List.range'_succ]
      rw [range] at small ⊢
      simp only [List.foldr_cons] at small ⊢
      let p : send.Plan := { length := L, first := F, later := T, count := c }
      have mulBound : F.val + (k.val + 1) * T.val < 2 ^ 64 := by
        have mul := Nat.mul_le_mul (show k.val + 1 ≤ 2 ^ 16 by omega)
          (show T.val ≤ 2 ^ 32 by omega)
        omega
      obtain ⟨en, hen, env⟩ := plan_end_spec p k (by omega) mulBound
      obtain ⟨st, hst, stv⟩ := plan_start_spec p k (by
        change F.val + k.val * T.val < 2 ^ 64
        have := Nat.mul_le_mul_right T.val (show k.val ≤ k.val + 1 by omega)
        omega)
      dsimp only [p] at hen env hst stv
      have bounds := starts k.val lt
      obtain ⟨len, hlen, lenv⟩ := ok_of_spec (U64.sub_spec (x := en) (y := st) (by omega))
      let header := if k = 0#u64 then fe else le
      have headerVal : (UScalar.cast .U64 header).val = if k.val = 0 then fe.val else le.val := by
        rw [usize_cast64]
        simp only [header, UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
        split <;> rfl
      have headerBound : header.val ≤ 60 := by dsimp [header]; split <;> assumption
      obtain ⟨wire, hwire, wirev⟩ := add_ok (UScalar.cast .U64 header) len
        (by rw [usize_cast64]; rw [lenv.1]; omega)
      have wv : wire.val = (if k.val = 0 then fe.val else le.val) +
          (IpSpec.planEnd L.val F.val T.val c.val k.val - IpSpec.planStart F.val T.val k.val) := by
        rw [wirev, headerVal, lenv.1, env, stv]
      have wb : wire.val + 1250 < 2 ^ 64 := by rw [wirev, usize_cast64, lenv.1]; omega
      obtain ⟨cost, hcost, cv⟩ := fragment_charge_any next wire
        (history && (k >= d.new)) false wb
      have kept : (history && (k >= d.new)) = true ↔ history ∧ d.new.val ≤ k.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]
      simp only [kept, wv, IpSpec.quoteRoom, Bool.false_eq_true, ↓reduceIte] at cv
      obtain ⟨charge1, hcharge, chargev⟩ := add_ok charge cost (by omega)
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
      have kv : k1.val = k.val + 1 := by simpa using k1v
      obtain ⟨out, hout, outv⟩ := ih (c.val - k1.val) (by omega) k1 charge1 (by omega)
        (by rw [chargev, cv, kv]; omega) rfl
      refine ⟨out, ?_, ?_⟩
      · simp only [cmp, lt, ↓reduceIte]
        have pick : (if k = 0#u64 then ok fe else ok le) = ok header := by
          dsimp [header]; split <;> rfl
        rw [pick, bind_ok]
        simp only [lift, bind_ok, hen, hst, hlen, hwire, hcost, hcharge, hk1]
        exact hout
      · rw [outv, chargev, cv, kv]; omega
    · have eq : k.val = c.val := by omega
      refine ⟨charge, by simp only [cmp, lt, ↓reduceIte], ?_⟩
      simp [eq]

end IpRust

#print axioms IpSpec.keepNewest_split
#print axioms IpSpec.keepNewest_append
#print axioms IpRust.usize_cast64
#print axioms IpRust.dropped_spec
#print axioms IpRust.oldest_sent_charges_loop_spec
#print axioms IpRust.oldest_sent_charges_spec
#print axioms IpRust.fragment_charge_any
#print axioms IpRust.fragment_charge_spec
#print axioms IpRust.transmit_fragments_loop0_spec
