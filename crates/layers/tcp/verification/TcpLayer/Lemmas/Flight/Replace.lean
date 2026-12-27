import TcpLayer.Lemmas.Flight.Mutate
import TcpLayer.Effect.Flight.Single
import TcpLayer.Effect.Flight.CountNonEmpty
import TcpLayer.Effect.Flight.ShiftGroups
import TcpLayer.Effect.Flight.WriteParts
import TcpLayer.Effect.Flight.ReplaceGroups
import Library
import TcpLayer.Effect.Flight.PacketRunEmpty

/-! # Totality and `FlightWf` preservation for flight group replacement

Proves totality and `FlightWf` preservation for:
- `flight.PacketRun.single`
- `flight.count_non_empty`, `flight.shift_groups`, `flight.write_parts`
- `flight.Flight.replace_groups`

All proofs read translated functions exclusively through `TcpLayer.Effect.Flight.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

private def zeroRun : assemble.Run := { start := 0#u64, «end» := 0#u64 }

/-- Non-empty `PacketRun` elements of a list (`start < end`). -/
def nonEmptyParts (L : List flight.PacketRun) : List flight.PacketRun :=
  L.filter (fun p => decide (p.start < p.end))

private theorem list_getD_set_self {α : Type _} (L : List α) (i : Nat) (v d : α) (hi : i < L.length) :
    (L.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hi),
    Option.getD_some, List.getElem_set_self]

private theorem list_getD_set_ne {α : Type _} (L : List α) (i j : Nat) (v d : α)
    (hj : j < L.length) (hne : i ≠ j) :
    (L.set i v).getD j d = L.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_set]; exact hj),
    List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some,
    List.getElem_set_ne hne]

theorem packet_run_single_total (start end_ : U64) {maxBound textBound : Nat}
    (hle : start.val ≤ end_.val) (hspan : end_.val - start.val ≤ 1073741826)
    (hmax : end_.val ≤ maxBound) (htext : end_.val ≤ textBound) :
    ∃ g : flight.PacketRun, flight.PacketRun.single start end_ = ok g ∧
      (g.start.val < g.end.val →
        g.start = start ∧ g.end = end_ ∧
        PacketGroupWf (g.start.val, g.end.val, g.packet_len.val) maxBound textBound) ∧
      (¬ g.start.val < g.end.val → g = flight.PacketRun.EMPTY) := by
  obtain ⟨plen, hsub, hplenv⟩ := Library.sub_ok end_ start hle
  have hmin := flight_smallest_mss_eq
  by_cases hsm : plen ≤ 16#u64
  · refine ⟨flight.PacketRun.EMPTY,
      (packet_run_single_effect start end_ _).mpr (.small hsub hmin hsm),
      fun h => by simp [flight.PacketRun.EMPTY_eq] at h, fun _ => rfl⟩
  · have h16 : (16#u64).val = 16 := rfl
    have hgt : 16 < plen.val := by change ¬ plen.val ≤ (16#u64).val at hsm; omega
    refine ⟨{ start := start, «end» := end_, packet_len := plen },
      (packet_run_single_effect start end_ _).mpr (.kept hsub hmin hsm),
      fun _ => ⟨rfl, rfl, by
        dsimp only [PacketGroupWf]
        refine ⟨by omega, by omega, by omega, ?_, hmax, htext⟩
        rw [hplenv]⟩,
      fun h => by dsimp only at h; omega⟩

private theorem flight_count_non_empty_total (parts : Slice flight.PacketRun) :
    ∃ cnt : Usize, flight.count_non_empty parts = ok cnt ∧
      cnt.val = (nonEmptyParts parts.val).length := by
  have h1u : (1#usize).val = 1 := rfl
  have hlen_max : parts.val.length ≤ Usize.max := by scalar_tac
  suffices hloop : ∀ (d : Nat) (i acc : Usize), parts.val.length - i.val ≤ d →
      i.val ≤ parts.val.length → acc.val ≤ i.val →
      ∃ out : Usize, Loop.LoopFold (Slice.len parts) (CountNonEmptyStep parts) i acc out ∧
        out.val = acc.val + (nonEmptyParts (parts.val.drop i.val)).length by
    obtain ⟨cnt, hrun, hcntv⟩ := hloop parts.val.length 0#usize 0#usize (by simp) (by simp) (by simp)
    exact ⟨cnt, (flight_count_non_empty_effect parts cnt).mpr hrun, by simpa using hcntv⟩
  intro d
  induction d with
  | zero =>
    intro i acc hd hi hacc
    have hge : ¬ i < Slice.len parts := by
      change ¬ i.val < (Slice.len parts).val; simp [Slice.len]; omega
    have hdrop : parts.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨acc, .done hge, by simp [nonEmptyParts, hdrop]⟩
  | succ d ih =>
    intro i acc hd hi hacc
    by_cases hlt : i < Slice.len parts
    · have hltv : i.val < parts.val.length := by
        simpa [Slice.len, Slice.length] using hlt
      obtain ⟨pr, hread, hpr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec parts i hltv)
      obtain ⟨i1, hi1, hi1v⟩ := Library.usize_add_ok i 1#usize (by omega)
      have hdrop : parts.val.drop i.val = pr :: parts.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hltv, hpr_eq]
      by_cases hne : pr.start < pr.end
      · obtain ⟨acc1, hadd, hacc1v⟩ := Library.usize_add_ok acc 1#usize (by omega)
        obtain ⟨out, hrest, houtv⟩ := ih i1 acc1 (by omega) (by omega) (by omega)
        refine ⟨out, .step hlt (.inc hread hne hadd) hi1 hrest, ?_⟩
        rw [hdrop]; simp only [nonEmptyParts, List.filter_cons, decide_eq_true hne, ↓reduceIte, List.length_cons]
        have hi1_eq : i1.val = i.val + 1 := by omega
        rw [hi1_eq] at houtv; simp only [nonEmptyParts] at houtv; omega
      · obtain ⟨out, hrest, houtv⟩ := ih i1 acc (by omega) (by omega) (by omega)
        refine ⟨out, .step hlt (.skip hread hne) hi1 hrest, ?_⟩
        rw [hdrop]; simp only [nonEmptyParts, List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        have hi1_eq : i1.val = i.val + 1 := by omega
        rw [hi1_eq] at houtv; simp only [nonEmptyParts] at houtv; omega
    · have hge : parts.val.length ≤ i.val := by
        change ¬ i.val < (Slice.len parts).val at hlt; simp [Slice.len] at hlt; omega
      have hdrop : parts.val.drop i.val = [] := List.drop_eq_nil_of_le hge
      exact ⟨acc, .done hlt, by simp [nonEmptyParts, hdrop]⟩

private theorem flight_shift_groups_total (groups : Slice assemble.Run)
    (head capacity len after_ count removed : Usize)
    (hcap_pos : 0 < capacity.val) (hcap_len : capacity.val = groups.val.length)
    (hhead : head.val < capacity.val)
    (hafter_le : after_.val ≤ len.val) (hlen_le : len.val ≤ capacity.val)
    (hrem_le : removed.val ≤ after_.val)
    (hnew_le : len.val - removed.val + count.val ≤ capacity.val) :
    ∃ groups' : Slice assemble.Run,
      flight.shift_groups groups head capacity len after_ count removed = ok groups' ∧
      groups'.val.length = groups.val.length ∧
      (∀ k, k < after_.val - removed.val →
        groups'.val.getD ((head.val + k) % capacity.val) zeroRun =
          groups.val.getD ((head.val + k) % capacity.val) zeroRun) ∧
      (∀ k, k < len.val - after_.val →
        groups'.val.getD ((head.val + (after_.val - removed.val + count.val + k)) % capacity.val) zeroRun =
          groups.val.getD ((head.val + (after_.val + k)) % capacity.val) zeroRun) := by
  have h1u : (1#usize).val = 1 := rfl
  have hcap_u := usize_le_max capacity
  by_cases hlt : count < removed
  · have hltv : count.val < removed.val := hlt
    obtain ⟨shift, hsub, hshiftv⟩ := Library.sub_ok removed count (by omega)
    suffices hloop : ∀ (d : Nat) (at_ : Usize) (g : Slice assemble.Run),
        len.val - at_.val ≤ d → after_.val ≤ at_.val → at_.val ≤ len.val →
        g.val.length = groups.val.length →
        (∀ k, k < after_.val - removed.val →
          g.val.getD ((head.val + k) % capacity.val) zeroRun =
            groups.val.getD ((head.val + k) % capacity.val) zeroRun) →
        (∀ k, at_.val ≤ k → k < len.val →
          g.val.getD ((head.val + k) % capacity.val) zeroRun =
            groups.val.getD ((head.val + k) % capacity.val) zeroRun) →
        (∀ k, k < at_.val - after_.val →
          g.val.getD ((head.val + (after_.val - shift.val + k)) % capacity.val) zeroRun =
            groups.val.getD ((head.val + (after_.val + k)) % capacity.val) zeroRun) →
        ∃ out : Slice assemble.Run,
          Loop.LoopFold len (ShiftLeftStep head capacity shift) at_ g out ∧
          out.val.length = groups.val.length ∧
          (∀ k, k < after_.val - removed.val →
            out.val.getD ((head.val + k) % capacity.val) zeroRun =
              groups.val.getD ((head.val + k) % capacity.val) zeroRun) ∧
          (∀ k, k < len.val - after_.val →
            out.val.getD ((head.val + (after_.val - shift.val + k)) % capacity.val) zeroRun =
              groups.val.getD ((head.val + (after_.val + k)) % capacity.val) zeroRun) by
      obtain ⟨out, hrun, hlen', hpre, hsuf⟩ := hloop len.val after_ groups (by omega) (le_refl _)
        hafter_le rfl (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ hk => by omega)
      refine ⟨out, (flight_shift_groups_effect groups head capacity len after_ count removed out).mpr
        (.left hlt hsub hrun), hlen', hpre, fun k hk => ?_⟩
      have heq : after_.val - removed.val + count.val + k = after_.val - shift.val + k := by omega
      rw [heq]; exact hsuf k hk
    intro d
    induction d with
    | zero =>
      intro at_ g hd hge hle hgl hpre hrem hdone
      have hng : ¬ at_ < len := by change ¬ at_.val < len.val; omega
      exact ⟨g, .done hng, hgl, hpre, fun k hk => hdone k (by omega)⟩
    | succ d ih =>
      intro at_ g hd hge hle hgl hpre hrem hdone
      by_cases hat : at_ < len
      · have hatv : at_.val < len.val := hat
        obtain ⟨src, hsrc, hsrcv, hsrc_lt⟩ := flight_index_total head capacity at_ hhead (by omega)
        have hsrc_len : src.val < g.val.length := by omega
        obtain ⟨r, hread, hr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec g src hsrc_len)
        have hr_get : r = groups.val.getD ((head.val + at_.val) % capacity.val) zeroRun := by
          rw [← hrem at_.val (le_refl _) hatv, ← hsrcv, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hsrc_len, Option.getD_some, hr_eq]
        obtain ⟨doff, hdoff, hdoffv⟩ := Library.sub_ok at_ shift (by omega)
        obtain ⟨dst, hdst, hdstv, hdst_lt⟩ := flight_index_total head capacity doff hhead (by omega)
        have hdst_len : dst.val < g.val.length := by omega
        obtain ⟨g1, hupd, hg1_set⟩ := Library.ok_of_spec (Slice.update_spec g dst r hdst_len)
        have hg1_eq : g1.val = g.val.set dst.val r := by rw [hg1_set]; exact Slice.set_val_eq _ _ _
        obtain ⟨at1, hat1, hat1v⟩ := Library.usize_add_ok at_ 1#usize (by omega)
        have hg1_len : g1.val.length = groups.val.length := by rw [hg1_eq, List.length_set]; exact hgl
        have hpre1 : ∀ k, k < after_.val - removed.val →
            g1.val.getD ((head.val + k) % capacity.val) zeroRun =
              groups.val.getD ((head.val + k) % capacity.val) zeroRun := by
          intro k hk
          have hne : dst.val ≠ (head.val + k) % capacity.val := by
            rw [hdstv]; intro heq; have := ring_idx_inj hcap_pos (by omega) (by omega) heq; omega
          have hlt_g : (head.val + k) % capacity.val < g.val.length := by
            have := Nat.mod_lt (head.val + k) hcap_pos; omega
          rw [hg1_eq, list_getD_set_ne _ _ _ _ _ hlt_g hne]; exact hpre k hk
        have hrem1 : ∀ k, at1.val ≤ k → k < len.val →
            g1.val.getD ((head.val + k) % capacity.val) zeroRun =
              groups.val.getD ((head.val + k) % capacity.val) zeroRun := by
          intro k hk1 hk2
          have hne : dst.val ≠ (head.val + k) % capacity.val := by
            rw [hdstv]; intro heq; have := ring_idx_inj hcap_pos (by omega) (by omega) heq; omega
          have hlt_g : (head.val + k) % capacity.val < g.val.length := by
            have := Nat.mod_lt (head.val + k) hcap_pos; omega
          rw [hg1_eq, list_getD_set_ne _ _ _ _ _ hlt_g hne]; exact hrem k (by omega) hk2
        have hdone1 : ∀ k, k < at1.val - after_.val →
            g1.val.getD ((head.val + (after_.val - shift.val + k)) % capacity.val) zeroRun =
              groups.val.getD ((head.val + (after_.val + k)) % capacity.val) zeroRun := by
          intro k hk
          by_cases hlast : k = at_.val - after_.val
          · have heq_off : after_.val - shift.val + k = doff.val := by omega
            have heq_src : after_.val + k = at_.val := by omega
            rw [heq_off, ← hdstv, heq_src, hg1_eq, list_getD_set_self _ _ _ _ hdst_len, hr_get]
          · have hne : dst.val ≠ (head.val + (after_.val - shift.val + k)) % capacity.val := by
              rw [hdstv]; intro heq; have := ring_idx_inj hcap_pos (by omega) (by omega) heq; omega
            have hlt_g : (head.val + (after_.val - shift.val + k)) % capacity.val < g.val.length := by
              have := Nat.mod_lt (head.val + (after_.val - shift.val + k)) hcap_pos; omega
            rw [hg1_eq, list_getD_set_ne _ _ _ _ _ hlt_g hne]; exact hdone k (by omega)
        obtain ⟨out, hrest, h1, h2, h3⟩ := ih at1 g1 (by omega) (by omega) (by omega) hg1_len hpre1 hrem1 hdone1
        exact ⟨out, .step hat (.mk hsrc hread hdoff hdst hupd) hat1 hrest, h1, h2, h3⟩
      · exact ⟨g, .done hat, hgl, hpre, fun k hk => hdone k (by
          change ¬ at_.val < len.val at hat; omega)⟩
  · by_cases hgt : count > removed
    · have hgtv : removed.val < count.val := hgt
      obtain ⟨shift, hsub, hshiftv⟩ := Library.sub_ok count removed (by omega)
      suffices hloop : ∀ (d : Nat) (at_ : Usize) (g : Slice assemble.Run),
          at_.val - after_.val ≤ d → after_.val ≤ at_.val → at_.val ≤ len.val →
          g.val.length = groups.val.length →
          (∀ k, k < at_.val →
            g.val.getD ((head.val + k) % capacity.val) zeroRun =
              groups.val.getD ((head.val + k) % capacity.val) zeroRun) →
          (∀ k, at_.val ≤ k → k < len.val →
            g.val.getD ((head.val + (k + shift.val)) % capacity.val) zeroRun =
              groups.val.getD ((head.val + k) % capacity.val) zeroRun) →
          ∃ out : Slice assemble.Run,
            Loop.LoopWhile (ShiftRightStep head capacity after_ shift) (ShiftRightDone after_)
              (g, at_) out ∧
            out.val.length = groups.val.length ∧
            (∀ k, k < after_.val - removed.val →
              out.val.getD ((head.val + k) % capacity.val) zeroRun =
                groups.val.getD ((head.val + k) % capacity.val) zeroRun) ∧
            (∀ k, k < len.val - after_.val →
              out.val.getD ((head.val + (after_.val + k + shift.val)) % capacity.val) zeroRun =
                groups.val.getD ((head.val + (after_.val + k)) % capacity.val) zeroRun) by
        obtain ⟨out, hrun, hlen', hpre, hsuf⟩ := hloop len.val len groups (by omega) hafter_le
          (le_refl _) rfl (fun _ _ => rfl) (fun _ hk1 hk2 => by omega)
        refine ⟨out, (flight_shift_groups_effect groups head capacity len after_ count removed out).mpr
          (.right hlt hgt hsub hrun), hlen', hpre, fun k hk => ?_⟩
        have heq : after_.val - removed.val + count.val + k = after_.val + k + shift.val := by omega
        rw [heq]; exact hsuf k hk
      intro d
      induction d with
      | zero =>
        intro at_ g hd hge hle hgl hpre hdone
        have hng : ¬ at_ > after_ := by change ¬ after_.val < at_.val; omega
        exact ⟨g, .done (.mk hng), hgl, fun k hk => hpre k (by omega),
          fun k hk => hdone (after_.val + k) (by omega) (by omega)⟩
      | succ d ih =>
        intro at_ g hd hge hle hgl hpre hdone
        by_cases hat : at_ > after_
        · have hatv : after_.val < at_.val := hat
          obtain ⟨at1, hdec, hat1v⟩ := Library.sub_ok at_ 1#usize (by omega)
          obtain ⟨src, hsrc, hsrcv, hsrc_lt⟩ := flight_index_total head capacity at1 hhead (by omega)
          have hsrc_len : src.val < g.val.length := by omega
          obtain ⟨r, hread, hr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec g src hsrc_len)
          have hr_get : r = groups.val.getD ((head.val + at1.val) % capacity.val) zeroRun := by
            rw [← hpre at1.val (by omega), ← hsrcv, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hsrc_len, Option.getD_some, hr_eq]
          obtain ⟨doff, hdoff, hdoffv⟩ := Library.usize_add_ok at1 shift (by omega)
          obtain ⟨dst, hdst, hdstv, hdst_lt⟩ := flight_index_total head capacity doff hhead (by omega)
          have hdst_len : dst.val < g.val.length := by omega
          obtain ⟨g1, hupd, hg1_set⟩ := Library.ok_of_spec (Slice.update_spec g dst r hdst_len)
          have hg1_eq : g1.val = g.val.set dst.val r := by rw [hg1_set]; exact Slice.set_val_eq _ _ _
          have hg1_len : g1.val.length = groups.val.length := by rw [hg1_eq, List.length_set]; exact hgl
          have hpre1 : ∀ k, k < at1.val →
              g1.val.getD ((head.val + k) % capacity.val) zeroRun =
                groups.val.getD ((head.val + k) % capacity.val) zeroRun := by
            intro k hk
            have hne : dst.val ≠ (head.val + k) % capacity.val := by
              rw [hdstv]; intro heq; have := ring_idx_inj hcap_pos (by omega) (by omega) heq; omega
            have hlt_g : (head.val + k) % capacity.val < g.val.length := by
              have := Nat.mod_lt (head.val + k) hcap_pos; omega
            rw [hg1_eq, list_getD_set_ne _ _ _ _ _ hlt_g hne]; exact hpre k (by omega)
          have hdone1 : ∀ k, at1.val ≤ k → k < len.val →
              g1.val.getD ((head.val + (k + shift.val)) % capacity.val) zeroRun =
                groups.val.getD ((head.val + k) % capacity.val) zeroRun := by
            intro k hk1 hk2
            by_cases hcur : k = at1.val
            · subst hcur
              have heq_off : at1.val + shift.val = doff.val := by omega
              rw [heq_off, ← hdstv, hg1_eq, list_getD_set_self _ _ _ _ hdst_len, hr_get]
            · have hne : dst.val ≠ (head.val + (k + shift.val)) % capacity.val := by
                rw [hdstv]; intro heq; have := ring_idx_inj hcap_pos (by omega) (by omega) heq; omega
              have hlt_g : (head.val + (k + shift.val)) % capacity.val < g.val.length := by
                have := Nat.mod_lt (head.val + (k + shift.val)) hcap_pos; omega
              rw [hg1_eq, list_getD_set_ne _ _ _ _ _ hlt_g hne]; exact hdone k (by omega) hk2
          obtain ⟨out, hrest, h1, h2, h3⟩ := ih at1 g1 (by omega) (by omega) (by omega) hg1_len hpre1 hdone1
          exact ⟨out, .step (.mk hat hdec hsrc hread hdoff hdst hupd) hrest, h1, h2, h3⟩
        · exact ⟨g, .done (.mk hat), hgl, fun k hk => hpre k (by omega), fun k hk => by
            have hat_eq : at_.val = after_.val := by change ¬ after_.val < at_.val at hat; omega
            exact hdone (after_.val + k) (by omega) (by omega)⟩
    · have heq : count.val = removed.val := by
        change ¬ count.val < removed.val at hlt
        change ¬ removed.val < count.val at hgt
        omega
      refine ⟨groups, (flight_shift_groups_effect groups head capacity len after_ count removed groups).mpr
        (.same hlt hgt), rfl, fun _ _ => rfl, fun k _ => ?_⟩
      have heq2 : after_.val - removed.val + count.val + k = after_.val + k := by omega
      rw [heq2]

private theorem flight_write_parts_total (groups : Slice assemble.Run)
    (head capacity first : Usize) (parts : Slice flight.PacketRun) (una : U64)
    {maxBound textBound : Nat}
    (hcap_pos : 0 < capacity.val) (hcap_len : capacity.val = groups.val.length)
    (hhead : head.val < capacity.val)
    (hfit : first.val + (nonEmptyParts parts.val).length ≤ capacity.val)
    (hroom : maxBound - una.val ≤ 2147483647) (hlim : maxBound < seq.LIMIT.val)
    (hparts_wf : ∀ p ∈ nonEmptyParts parts.val,
      PacketGroupWf (p.start.val, p.end.val, p.packet_len.val) maxBound textBound) :
    ∃ groups' : Slice assemble.Run,
      flight.write_parts groups head capacity first parts una = ok groups' ∧
      groups'.val.length = groups.val.length ∧
      (∀ (k : Nat) (hk : k < (nonEmptyParts parts.val).length),
        let p := (nonEmptyParts parts.val)[k]
        let u := flightSlotUnpack (groups'.val.getD ((head.val + (first.val + k)) % capacity.val) zeroRun)
        PacketGroupWf u maxBound textBound ∧ p.start.val ≤ u.1 ∧ u.2.1 = p.end.val ∧ u.2.2 = p.packet_len.val) ∧
      (∀ off, off < capacity.val →
        (off < first.val ∨ first.val + (nonEmptyParts parts.val).length ≤ off) →
        groups'.val.getD ((head.val + off) % capacity.val) zeroRun =
          groups.val.getD ((head.val + off) % capacity.val) zeroRun) := by
  have h1u : (1#usize).val = 1 := rfl
  have hcap_u := usize_le_max capacity
  have hplen_max : parts.val.length ≤ Usize.max := by scalar_tac
  suffices hloop : ∀ (d : Nat) (j at_ : Usize) (g : Slice assemble.Run),
      parts.val.length - j.val ≤ d → j.val ≤ parts.val.length →
      at_.val + (nonEmptyParts (parts.val.drop j.val)).length ≤ capacity.val →
      g.val.length = groups.val.length →
      ∃ out : Slice assemble.Run, ∃ at' : Usize,
        Loop.LoopFold (Slice.len parts) (WritePartsStep head capacity parts una) j (g, at_) (out, at') ∧
        out.val.length = groups.val.length ∧
        (∀ (k : Nat) (hk : k < (nonEmptyParts (parts.val.drop j.val)).length),
          let p := (nonEmptyParts (parts.val.drop j.val))[k]
          let u := flightSlotUnpack (out.val.getD ((head.val + (at_.val + k)) % capacity.val) zeroRun)
          PacketGroupWf u maxBound textBound ∧ p.start.val ≤ u.1 ∧ u.2.1 = p.end.val ∧ u.2.2 = p.packet_len.val) ∧
        (∀ off, off < capacity.val →
          (off < at_.val ∨ at_.val + (nonEmptyParts (parts.val.drop j.val)).length ≤ off) →
          out.val.getD ((head.val + off) % capacity.val) zeroRun =
            g.val.getD ((head.val + off) % capacity.val) zeroRun) by
    obtain ⟨out, at', hrun, hlen', hmid, hout⟩ := hloop parts.val.length 0#usize first groups
      (by simp) (by simp) (by simpa using hfit) rfl
    exact ⟨out, (flight_write_parts_effect groups head capacity first parts una out).mpr ⟨at', hrun⟩,
      hlen', by simpa using hmid, by simpa using hout⟩
  intro d
  induction d with
  | zero =>
    intro j at_ g hd hj hfit_j hgl
    have hge : ¬ j < Slice.len parts := by
      change ¬ j.val < (Slice.len parts).val; simp [Slice.len]; omega
    have hdrop : parts.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨g, at_, .done hge, hgl, fun k hk => by simp [nonEmptyParts, hdrop] at hk, fun _ _ _ => rfl⟩
  | succ d ih =>
    intro j at_ g hd hj hfit_j hgl
    by_cases hlt : j < Slice.len parts
    · have hltv : j.val < parts.val.length := by simpa [Slice.len, Slice.length] using hlt
      obtain ⟨part, hread, hpart_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec parts j hltv)
      obtain ⟨j1, hj1, hj1v⟩ := Library.usize_add_ok j 1#usize (by omega)
      have hj1_eq : j1.val = j.val + 1 := by omega
      have hdrop : parts.val.drop j.val = part :: parts.val.drop j1.val := by
        rw [hj1_eq, List.drop_eq_getElem_cons hltv, hpart_eq]
      by_cases hne : part.start < part.end
      · have hne_drop : nonEmptyParts (parts.val.drop j.val) =
            part :: nonEmptyParts (parts.val.drop j1.val) := by
          rw [hdrop]; simp only [nonEmptyParts, List.filter_cons, decide_eq_true hne, ↓reduceIte]
        have hpart_mem : part ∈ nonEmptyParts parts.val := by
          simp only [nonEmptyParts, List.mem_filter, decide_eq_true hne, and_true]
          rw [hpart_eq]; exact List.getElem_mem hltv
        have hpwf := hparts_wf part hpart_mem
        obtain ⟨packed, hpack, hpack_wf, hpack_st, hpack_en, hpack_pl⟩ :=
          packet_run_pack_total part una hpwf hroom hlim
        have hat_lt : at_.val < capacity.val := by
          rw [hne_drop, List.length_cons] at hfit_j; omega
        obtain ⟨idx, hidx, hidxv, hidx_lt⟩ := flight_index_total head capacity at_ hhead hat_lt
        have hidx_len : idx.val < g.val.length := by omega
        obtain ⟨g1, hupd, hg1_set⟩ := Library.ok_of_spec (Slice.update_spec g idx packed hidx_len)
        have hg1_eq : g1.val = g.val.set idx.val packed := by rw [hg1_set]; exact Slice.set_val_eq _ _ _
        obtain ⟨at1, hat1, hat1v⟩ := Library.usize_add_ok at_ 1#usize (by omega)
        have hg1_len : g1.val.length = groups.val.length := by rw [hg1_eq, List.length_set]; exact hgl
        have hfit1 : at1.val + (nonEmptyParts (parts.val.drop j1.val)).length ≤ capacity.val := by
          rw [hne_drop, List.length_cons] at hfit_j; omega
        obtain ⟨out, at', hrest, hlen', hmid1, hout1⟩ := ih j1 at1 g1 (by omega) (by omega) hfit1 hg1_len
        refine ⟨out, at', .step hlt (.write hread hne hpack hidx hupd hat1) hj1 hrest, hlen', ?_, ?_⟩
        · intro k hk
          cases k with
          | zero =>
            have hout_at := hout1 at_.val hat_lt (Or.inl (by omega))
            have h0 : at_.val + 0 = at_.val := by omega
            have hget_g1 : g1.val.getD ((head.val + at_.val) % capacity.val) zeroRun = packed := by
              rw [← hidxv, hg1_eq, list_getD_set_self _ _ _ _ hidx_len]
            dsimp only
            simp only [hne_drop, List.getElem_cons_zero]
            rw [h0, hout_at, hget_g1]
            exact ⟨hpack_wf, hpack_st, hpack_en, hpack_pl⟩
          | succ k' =>
            have hk' : k' < (nonEmptyParts (parts.val.drop j1.val)).length := by
              rw [hne_drop, List.length_cons] at hk; omega
            have hrec := hmid1 k' hk'
            dsimp only at hrec ⊢
            have heq_p : (nonEmptyParts (parts.val.drop j.val))[k' + 1]'hk =
                (nonEmptyParts (parts.val.drop j1.val))[k']'hk' := by
              simp [hne_drop]
            have heq_off : at_.val + (k' + 1) = at1.val + k' := by omega
            rw [heq_p, heq_off]; exact hrec
        · intro off hoff hside
          have hside1 : off < at1.val ∨ at1.val + (nonEmptyParts (parts.val.drop j1.val)).length ≤ off := by
            rw [hne_drop, List.length_cons] at hside; omega
          rw [hout1 off hoff hside1]
          have hne_idx : idx.val ≠ (head.val + off) % capacity.val := by
            rw [hidxv]; intro heq
            have := ring_idx_inj hcap_pos hat_lt hoff heq
            rw [hne_drop, List.length_cons] at hside; omega
          have hoff_len : (head.val + off) % capacity.val < g.val.length := by
            have := Nat.mod_lt (head.val + off) hcap_pos; omega
          rw [hg1_eq, list_getD_set_ne _ _ _ _ _ hoff_len hne_idx]
      · have hne_drop : nonEmptyParts (parts.val.drop j.val) = nonEmptyParts (parts.val.drop j1.val) := by
          rw [hdrop]; simp only [nonEmptyParts, List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        have hfit1 : at_.val + (nonEmptyParts (parts.val.drop j1.val)).length ≤ capacity.val := by
          rw [← hne_drop]; exact hfit_j
        obtain ⟨out, at', hrest, hlen', hmid1, hout1⟩ := ih j1 at_ g (by omega) (by omega) hfit1 hgl
        refine ⟨out, at', .step hlt (.skip hread hne) hj1 hrest, hlen', ?_, ?_⟩
        · intro k hk
          have hk' : k < (nonEmptyParts (parts.val.drop j1.val)).length := by rw [← hne_drop]; exact hk
          have hrec := hmid1 k hk'
          have heq_p : (nonEmptyParts (parts.val.drop j.val))[k]'hk =
              (nonEmptyParts (parts.val.drop j1.val))[k]'hk' := by simp [hne_drop]
          simpa only [heq_p] using hrec
        · intro off hoff hside
          rw [hne_drop] at hside; exact hout1 off hoff hside
    · have hge : parts.val.length ≤ j.val := by
        change ¬ j.val < (Slice.len parts).val at hlt; simp [Slice.len] at hlt; omega
      have hdrop : parts.val.drop j.val = [] := List.drop_eq_nil_of_le hge
      exact ⟨g, at_, .done hlt, hgl, fun k hk => by simp [nonEmptyParts, hdrop] at hk, fun _ _ _ => rfl⟩

/-- How every group of `f'` after `replace_groups` originates from `f` or `parts`,
or else `replace_groups` overflowed the arena and cleared both groups and retry. -/
def ReplaceGroupsOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f f' : flight.Flight E)
    (first after_ : Usize) (parts : Slice flight.PacketRun) : Prop :=
  (f'.len.val = 0 ∧ f'.retry_end = 0#u64 ∧ f'.pending_packet_end = 0#u64) ∨
  (f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
   f'.pending_packet_end = f.pending_packet_end ∧
   ∀ i, i < f'.len.val →
     (∃ k, (k < first.val ∨ (after_.val ≤ k ∧ k < f.len.val)) ∧
       (flightGroupAt lw f k).1 ≤ (flightGroupAt lw f' i).1 ∧
       (flightGroupAt lw f' i).2.1 = (flightGroupAt lw f k).2.1 ∧
       (flightGroupAt lw f' i).2.2 = (flightGroupAt lw f k).2.2) ∨
     (∃ p ∈ nonEmptyParts parts.val,
       p.start.val ≤ (flightGroupAt lw f' i).1 ∧
       (flightGroupAt lw f' i).2.1 = p.end.val ∧
       (flightGroupAt lw f' i).2.2 = p.packet_len.val))

theorem flight_replace_groups_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hcap_pos : ∀ a, f.arena = some a → f.capacity.val = (lw.view a).length ∧ 0 < f.capacity.val)
    (hlim : maxBound < seq.LIMIT.val)
    (first after_ : Usize) (parts : Slice flight.PacketRun) (una_ : U64)
    (hroom : maxBound - una_.val ≤ 2147483647)
    (hfa : first.val ≤ after_.val) (haf : after_.val ≤ f.len.val)
    (hparts_wf : ∀ p ∈ nonEmptyParts parts.val,
      PacketGroupWf (p.start.val, p.end.val, p.packet_len.val) maxBound textBound)
    (hparts_sorted : (nonEmptyParts parts.val).Pairwise (fun a b => a.end.val ≤ b.start.val))
    (hparts_iss : ∀ p ∈ nonEmptyParts parts.val, iss < p.start.val)
    (hleft : ∀ i p, i < first.val → p ∈ nonEmptyParts parts.val →
      (flightGroupAt lw f i).2.1 ≤ p.start.val)
    (hright : ∀ j p, after_.val ≤ j → j < f.len.val → p ∈ nonEmptyParts parts.val →
      p.end.val ≤ (flightGroupAt lw f j).1) :
    ∃ f' : flight.Flight E,
      flight.Flight.replace_groups eR eM f first after_ parts una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      ReplaceGroupsOrigin lw f f' first after_ parts := by
  have h1u : (1#usize).val = 1 := rfl
  have hlim64 : seq.LIMIT.val ≤ UScalar.max .U64 := by rw [seq.LIMIT_val, u64_max_eq]; omega
  obtain ⟨count, hcnt, hcntv⟩ := flight_count_non_empty_total parts
  obtain ⟨removed, hrem, hremv⟩ := Library.sub_ok after_ first hfa
  obtain ⟨base, hbase, hbasev⟩ := Library.sub_ok f.len removed (by omega)
  have hlen_le_cap := hwf.cap.len_le_cap
  obtain ⟨room, hroom_u, hroomv⟩ := Library.sub_ok f.capacity base (by omega)
  by_cases hover : count > room
  · let f1 : flight.Flight E := { f with len := 0#usize, tail := { f.tail with packet_len := 0#u64 } }
    let f2 := flightCancelled f1
    have hwf1 : FlightWf lw f1 iss una maxBound textBound :=
      hwf.of_clear_groups
    exact ⟨f2, (flight_replace_groups_effect eR eM f first after_ parts una_ f2).mpr
      (.overflow hcnt hrem hbase hroom_u hover (flight_clear_groups_eq f) (flight_cancel_retry_eq f1)),
      hwf1.of_cancel_retry, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hfits : count.val ≤ room.val := by change ¬ room.val < count.val at hover; omega
    have hcap_u := usize_le_max f.capacity
    obtain ⟨new_len, hnl, hnlv⟩ := Library.usize_add_ok base count (by omega)
    cases ha : f.arena with
    | none =>
      have hlen0 : f.len.val = 0 := by have hc := hwf.cap.cap_ok; rw [ha] at hc; exact hc.2.2
      exact ⟨f, (flight_replace_groups_effect eR eM f first after_ parts una_ f).mpr
        (.no_arena hcnt hrem hbase hroom_u hover hnl ha), hwf,
        Or.inr ⟨rfl, rfl, rfl, fun _ hi => by omega⟩⟩
    | some a =>
      obtain ⟨hcap_len, hcap_gt⟩ := hcap_pos a ha
      have hhead_lt : f.head.val < f.capacity.val := by
        have hc := hwf.cap.cap_ok; rw [ha] at hc
        rcases hc with ⟨_, hhd, _⟩ | ⟨_, _, hgt⟩
        · omega
        · exact (hgt hcap_gt).1
      obtain ⟨back, hmut, hview_back⟩ := lw.as_mut a
      have hspill_ex : ∃ g1 : Slice assemble.Run,
          SpillTail f una_ (lw.view a) g1 ∧
          g1.val.length = (lw.view a).val.length ∧
          (∀ i, i < f.len.val →
            let u := flightSlotUnpack (g1.val.getD ((f.head.val + i) % f.capacity.val) zeroRun)
            PacketGroupWf u maxBound textBound ∧
            (flightGroupAt lw f i).1 ≤ u.1 ∧ u.2.1 = (flightGroupAt lw f i).2.1 ∧
            u.2.2 = (flightGroupAt lw f i).2.2) := by
        by_cases he : f.len = 0#usize
        · have hf0 : f.len.val = 0 := by rw [he]; rfl
          exact ⟨lw.view a, .skip he, rfl, fun i hi => by omega⟩
        · have hf_pos : 0 < f.len.val := by
            by_contra hle; exact he (UScalar.eq_of_val_eq (by change f.len.val = 0; omega))
          have htail_wf : PacketGroupWf (f.tail.start.val, f.tail.end.val, f.tail.packet_len.val)
              maxBound textBound := by
            have h := hwf.groups_wf (f.len.val - 1) (by omega)
            have hlast : f.len.val - 1 + 1 = f.len.val := by omega
            simpa [flightGroupAt, hlast] using h
          obtain ⟨packed, hpack, hpack_wf, hpack_st, hpack_en, hpack_pl⟩ :=
            packet_run_pack_total f.tail una_ htail_wf hroom hlim
          obtain ⟨loff, hloff, hloffv⟩ := Library.sub_ok f.len 1#usize (by omega)
          obtain ⟨idx, hidx, hidxv, hidx_lt⟩ := flight_index_total f.head f.capacity loff hhead_lt (by omega)
          have hidx_len : idx.val < (lw.view a).val.length := by
            simpa [Slice.length] using hidx_lt.trans_eq hcap_len
          obtain ⟨g1, hupd, hg1_set⟩ := Library.ok_of_spec (Slice.update_spec (lw.view a) idx packed hidx_len)
          have hg1_eq : g1.val = (lw.view a).val.set idx.val packed := by
            rw [hg1_set]; exact Slice.set_val_eq _ _ _
          refine ⟨g1, .write he hpack hloff hidx hupd, by rw [hg1_eq, List.length_set], fun i hi => ?_⟩
          by_cases hlast : i + 1 = f.len.val
          · have heq_idx : (f.head.val + i) % f.capacity.val = idx.val := by rw [hidxv]; congr 1; omega
            dsimp only
            rw [heq_idx, hg1_eq, list_getD_set_self _ _ _ _ hidx_len]
            simp only [flightGroupAt, hlast, ↓reduceIte]
            exact ⟨hpack_wf, hpack_st, hpack_en, hpack_pl⟩
          · have hne_idx : idx.val ≠ (f.head.val + i) % f.capacity.val := by
              rw [hidxv]; intro heq
              have := ring_idx_inj hcap_gt (by omega) (by omega) heq; omega
            have hi_len : (f.head.val + i) % f.capacity.val < (lw.view a).val.length := by
              have := Nat.mod_lt (f.head.val + i) hcap_gt; simpa [Slice.length] using this.trans_eq hcap_len
            dsimp only
            rw [hg1_eq, list_getD_set_ne _ _ _ _ _ hi_len hne_idx]
            have hgw := hwf.groups_wf i hi
            simp only [flightGroupAt, hlast, ↓reduceIte, ha] at hgw ⊢
            exact ⟨hgw, le_refl _, rfl, rfl⟩
      obtain ⟨g1, hspill, hg1_len, hg1_slots⟩ := hspill_ex
      have hcap_g1 : f.capacity.val = g1.val.length := by rw [hg1_len]; exact hcap_len
      obtain ⟨g2, hshift, hg2_len, hg2_pre, hg2_suf⟩ :=
        flight_shift_groups_total g1 f.head f.capacity f.len after_ count removed
          hcap_gt hcap_g1 hhead_lt haf hlen_le_cap (by omega) (by omega)
      have hcap_g2 : f.capacity.val = g2.val.length := by rw [hg2_len]; exact hcap_g1
      obtain ⟨g3, hwrite, hg3_len, hg3_mid, hg3_out⟩ :=
        flight_write_parts_total g2 f.head f.capacity first parts una_
          hcap_gt hcap_g2 hhead_lt (by omega) hroom hlim hparts_wf
      have hg3_len_a : g3.length = (lw.view a).length := by
        show g3.val.length = (lw.view a).val.length; omega
      have hvb : lw.view (back g3) = g3 := hview_back g3 hg3_len_a
      have hslot_g3 : ∀ i, i < new_len.val →
          PacketGroupWf (flightSlotUnpack (g3.val.getD ((f.head.val + i) % f.capacity.val) zeroRun))
            maxBound textBound := by
        intro i hi
        by_cases h1 : i < first.val
        · have hout := hg3_out i (by omega) (Or.inl h1)
          have hpre := hg2_pre i (by omega)
          rw [hout, hpre]; exact (hg1_slots i (by omega)).1
        · by_cases h2 : i < first.val + count.val
          · have hk : i - first.val < (nonEmptyParts parts.val).length := by omega
            have heq : first.val + (i - first.val) = i := by omega
            have hmid := hg3_mid (i - first.val) hk
            rw [heq] at hmid; exact hmid.1
          · have hout := hg3_out i (by omega) (Or.inr (by omega))
            have hk : i - (first.val + count.val) < f.len.val - after_.val := by omega
            have heq : after_.val - removed.val + count.val + (i - (first.val + count.val)) = i := by omega
            have hsuf := hg2_suf (i - (first.val + count.val)) hk
            rw [heq] at hsuf
            rw [hout, hsuf]; exact (hg1_slots (after_.val + (i - (first.val + count.val))) (by omega)).1
      have hslot_sorted : ∀ i j, i < j → j < new_len.val →
          (flightSlotUnpack (g3.val.getD ((f.head.val + i) % f.capacity.val) zeroRun)).2.1 ≤
            (flightSlotUnpack (g3.val.getD ((f.head.val + j) % f.capacity.val) zeroRun)).1 := by
        intro i j hij hj
        have hpre_val : ∀ x, x < first.val →
            let u := flightSlotUnpack (g3.val.getD ((f.head.val + x) % f.capacity.val) zeroRun)
            (flightGroupAt lw f x).1 ≤ u.1 ∧ u.2.1 = (flightGroupAt lw f x).2.1 := by
          intro x hx
          have hout := hg3_out x (by omega) (Or.inl hx)
          have hpre := hg2_pre x (by omega)
          have h := hg1_slots x (by omega)
          dsimp only at h ⊢; rw [hout, hpre]; exact ⟨h.2.1, h.2.2.1⟩
        have hmid_val : ∀ (x : Nat) (hx1 : first.val ≤ x) (hx2 : x < first.val + count.val),
            let k := x - first.val
            have hk : k < (nonEmptyParts parts.val).length := by omega
            let p := (nonEmptyParts parts.val)[k]'hk
            let u := flightSlotUnpack (g3.val.getD ((f.head.val + x) % f.capacity.val) zeroRun)
            p.start.val ≤ u.1 ∧ u.2.1 = p.end.val := by
          intro x hx1 hx2
          have hk : x - first.val < (nonEmptyParts parts.val).length := by omega
          have heq : first.val + (x - first.val) = x := by omega
          have h := hg3_mid (x - first.val) hk
          dsimp only at h ⊢; rw [heq] at h; exact ⟨h.2.1, h.2.2.1⟩
        have hsuf_val : ∀ x, first.val + count.val ≤ x → x < new_len.val →
            let orig := after_.val + (x - (first.val + count.val))
            let u := flightSlotUnpack (g3.val.getD ((f.head.val + x) % f.capacity.val) zeroRun)
            (flightGroupAt lw f orig).1 ≤ u.1 ∧ u.2.1 = (flightGroupAt lw f orig).2.1 := by
          intro x hx1 hx2
          have hout := hg3_out x (by omega) (Or.inr (by omega))
          have hk : x - (first.val + count.val) < f.len.val - after_.val := by omega
          have heq : after_.val - removed.val + count.val + (x - (first.val + count.val)) = x := by omega
          have hsuf := hg2_suf (x - (first.val + count.val)) hk
          rw [heq] at hsuf
          have h := hg1_slots (after_.val + (x - (first.val + count.val))) (by omega)
          dsimp only at h ⊢; rw [hout, hsuf]; exact ⟨h.2.1, h.2.2.1⟩
        by_cases hi1 : i < first.val
        · have hi_v := hpre_val i hi1
          by_cases hj1 : j < first.val
          · have hj_v := hpre_val j hj1
            have hs := hwf.groups_sorted i j hij (by omega); omega
          · by_cases hj2 : j < first.val + count.val
            · have hj_v := hmid_val j (by omega) hj2
              have hkj : j - first.val < (nonEmptyParts parts.val).length := by omega
              have hmem := List.getElem_mem hkj
              have hl := hleft i _ hi1 hmem; omega
            · have hj_v := hsuf_val j (by omega) hj
              have hs := hwf.groups_sorted i (after_.val + (j - (first.val + count.val))) (by omega) (by omega)
              omega
        · by_cases hi2 : i < first.val + count.val
          · have hi_v := hmid_val i (by omega) hi2
            have hki : i - first.val < (nonEmptyParts parts.val).length := by omega
            by_cases hj2 : j < first.val + count.val
            · have hj_v := hmid_val j (by omega) hj2
              have hkj : j - first.val < (nonEmptyParts parts.val).length := by omega
              have hpw := List.pairwise_iff_getElem.mp hparts_sorted (i - first.val) (j - first.val) hki hkj (by omega)
              omega
            · have hj_v := hsuf_val j (by omega) hj
              have hr := hright (after_.val + (j - (first.val + count.val))) _ (by omega) (by omega)
                (List.getElem_mem hki)
              omega
          · have hi_v := hsuf_val i (by omega) (by omega)
            have hj_v := hsuf_val j (by omega) hj
            have hs := hwf.groups_sorted (after_.val + (i - (first.val + count.val)))
              (after_.val + (j - (first.val + count.val))) (by omega) (by omega)
            omega
      have hslot_iss : ∀ i, i < new_len.val →
          iss < (flightSlotUnpack (g3.val.getD ((f.head.val + i) % f.capacity.val) zeroRun)).1 := by
        intro i hi
        by_cases h1 : i < first.val
        · have hout := hg3_out i (by omega) (Or.inl h1)
          have hpre := hg2_pre i (by omega)
          rw [hout, hpre]
          exact Nat.lt_of_lt_of_le (hwf.groups_past_iss i (by omega)) (hg1_slots i (by omega)).2.1
        · by_cases h2 : i < first.val + count.val
          · have hk : i - first.val < (nonEmptyParts parts.val).length := by omega
            have heq : first.val + (i - first.val) = i := by omega
            have hmid := hg3_mid (i - first.val) hk
            rw [heq] at hmid
            exact Nat.lt_of_lt_of_le (hparts_iss _ (List.getElem_mem hk)) hmid.2.1
          · have hout := hg3_out i (by omega) (Or.inr (by omega))
            have hk : i - (first.val + count.val) < f.len.val - after_.val := by omega
            have heq : after_.val - removed.val + count.val + (i - (first.val + count.val)) = i := by omega
            have hsuf := hg2_suf (i - (first.val + count.val)) hk
            rw [heq] at hsuf
            rw [hout, hsuf]
            exact Nat.lt_of_lt_of_le (hwf.groups_past_iss _ (by omega))
              (hg1_slots (after_.val + (i - (first.val + count.val))) (by omega)).2.1
      by_cases hnz : new_len = 0#usize
      · let f_mid : flight.Flight E := { f with arena := some (back g3) }
        let f' : flight.Flight E := { f_mid with len := 0#usize, tail := { f_mid.tail with packet_len := 0#u64 } }
        have hcap_mid : FlightCapWf lw f_mid := by
          refine ⟨?_⟩; show (f.capacity = core.num.Usize.MAX ∧ _) ∨ _
          right; refine ⟨by rw [hvb, hg3_len_a]; exact hcap_len, fun hz => by dsimp only [f_mid] at hz; omega,
            fun _ => ⟨hhead_lt, hlen_le_cap⟩⟩
        have hwf' : FlightWf lw f' iss una maxBound textBound :=
          hwf.of_groups_from hcap_mid.of_clear_groups (fun _ => by simp [f']) id
            (fun _ hi => by simp [f'] at hi) (fun _ _ _ hj => by simp [f'] at hj)
            (fun _ hi => by simp [f'] at hi) hwf.retry_end_le hwf.retry_after_syn
            (fun _ => by
              change 0 < (lw.view (back g3)).length
              rw [hvb, hg3_len_a, ← hcap_len]
              exact hcap_gt)
        exact ⟨f', (flight_replace_groups_effect eR eM f first after_ parts una_ f').mpr
          (.to_empty hcnt hrem hbase hroom_u hover hnl ha hmut hspill hshift hwrite hnz
            (flight_clear_groups_eq f_mid)), hwf',
          Or.inr ⟨rfl, rfl, rfl, fun _ hi => by simp [f'] at hi⟩⟩
      · have hnl_pos : 0 < new_len.val := by
          by_contra hle; exact hnz (UScalar.eq_of_val_eq (by change new_len.val = 0; omega))
        obtain ⟨loff, hloff, hloffv⟩ := Library.sub_ok new_len 1#usize (by omega)
        obtain ⟨idx, hidx, hidxv, hidx_lt⟩ := flight_index_total f.head f.capacity loff hhead_lt (by omega)
        have hidx_len : idx.val < g3.val.length := by omega
        obtain ⟨slot, hread, hslot_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec g3 idx hidx_len)
        have hslot_get : g3.val.getD ((f.head.val + loff.val) % f.capacity.val) zeroRun = slot := by
          rw [← hidxv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_len, Option.getD_some, hslot_eq]
        have hlast_wf := hslot_g3 loff.val (by omega)
        rw [hslot_get] at hlast_wf
        dsimp only [PacketGroupWf, flightSlotUnpack] at hlast_wf
        obtain ⟨tail', hunpack, hts, hte, htp⟩ := packet_run_unpack_total slot (by omega)
        let f' : flight.Flight E := { f with arena := some (back g3), len := new_len, tail := tail' }
        have hgrp_eq : ∀ i, i < new_len.val →
            flightGroupAt lw f' i =
              flightSlotUnpack (g3.val.getD ((f.head.val + i) % f.capacity.val) zeroRun) := by
          intro i hi
          by_cases hlast : i + 1 = new_len.val
          · have hil : i = loff.val := by omega
            subst hil
            simp only [flightGroupAt, hlast, ↓reduceIte, f']
            rw [hslot_get, flightSlotUnpack, hts, hte, htp]
          · simp only [flightGroupAt, hlast, ↓reduceIte, f', hvb, zeroRun]
        have hcap' : FlightCapWf lw f' := by
          refine ⟨?_⟩; show (f.capacity = core.num.Usize.MAX ∧ _) ∨ _
          right; refine ⟨by rw [hvb, hg3_len_a]; exact hcap_len, fun hz => by dsimp only [f'] at hz; omega,
            fun _ => ⟨hhead_lt, by simp [f']; omega⟩⟩
        have hwf' : FlightWf lw f' iss una maxBound textBound :=
          { cap := hcap'
            empty_tail := fun hz => by simp [f'] at hz; omega
            groups_wf := fun i hi => by rw [hgrp_eq i hi]; exact hslot_g3 i hi
            groups_sorted := fun i j hij hj => by
              dsimp only [f'] at hj
              rw [hgrp_eq i (by omega), hgrp_eq j hj]; exact hslot_sorted i j hij hj
            groups_past_iss := fun i hi => by rw [hgrp_eq i hi]; exact hslot_iss i hi
            retry_end_le := hwf.retry_end_le
            retry_after_syn := hwf.retry_after_syn
            fin_storage := fun _ => by
              change 0 < (lw.view (back g3)).length
              rw [hvb, hg3_len_a, ← hcap_len]
              exact hcap_gt }
        have horig : ReplaceGroupsOrigin lw f f' first after_ parts := by
          right
          refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
          have hi' : i < new_len.val := hi
          rw [hgrp_eq i hi']
          by_cases h1 : i < first.val
          · have hout := hg3_out i (by omega) (Or.inl h1)
            have hpre := hg2_pre i (by omega)
            obtain ⟨_, slotStart, slotEnd, packetLength⟩ := hg1_slots i (by omega)
            rw [hout, hpre]
            exact Or.inl ⟨i, Or.inl h1, slotStart, slotEnd, packetLength⟩
          · by_cases h2 : i < first.val + count.val
            · have hk : i - first.val < (nonEmptyParts parts.val).length := by omega
              have heq : first.val + (i - first.val) = i := by omega
              have hmid := hg3_mid (i - first.val) hk
              rw [heq] at hmid
              obtain ⟨_, slotStart, slotEnd, packetLength⟩ := hmid
              exact Or.inr ⟨(nonEmptyParts parts.val)[i - first.val]'hk, List.getElem_mem hk,
                slotStart, slotEnd, packetLength⟩
            · have hout := hg3_out i (by omega) (Or.inr (by omega))
              have hk : i - (first.val + count.val) < f.len.val - after_.val := by omega
              have heq : after_.val - removed.val + count.val + (i - (first.val + count.val)) = i := by omega
              have hsuf := hg2_suf (i - (first.val + count.val)) hk
              rw [heq] at hsuf
              obtain ⟨_, slotStart, slotEnd, packetLength⟩ :=
                hg1_slots (after_.val + (i - (first.val + count.val))) (by omega)
              rw [hout, hsuf]
              exact Or.inl ⟨after_.val + (i - (first.val + count.val)), Or.inr ⟨by omega, by omega⟩,
                slotStart, slotEnd, packetLength⟩
        exact ⟨f', (flight_replace_groups_effect eR eM f first after_ parts una_ f').mpr
          (.updated hcnt hrem hbase hroom_u hover hnl ha hmut hspill hshift hwrite hnz
            hloff hidx hread hunpack), hwf', horig⟩

/-- Parts ordered where both are non-empty stay ordered once the empty ones are dropped. -/
theorem pairwise_nonEmptyParts {L : List flight.PacketRun}
    (h : L.Pairwise (fun a b => a.start.val < a.end.val → b.start.val < b.end.val → a.end.val ≤ b.start.val)) :
    (nonEmptyParts L).Pairwise (fun a b => a.end.val ≤ b.start.val) := by
  induction L with
  | nil => simp [nonEmptyParts]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hhead, htail⟩
    simp only [nonEmptyParts, List.filter_cons]
    split
    · rename_i hx
      have hxv : x.start.val < x.end.val := of_decide_eq_true hx
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htail⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      exact hhead y hy.1 hxv hy.2
    · exact ih htail

end TcpLayerFlight
