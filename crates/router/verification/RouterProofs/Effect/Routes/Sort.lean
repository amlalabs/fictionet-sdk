import FictionetRouter.Groups.order_prepare_loop
import FictionetRouter.Groups.table_Table_prepare_routes
import RouterProofs.Effect.Routes.Merge
import RouterProofs.Inv.Room

/-! # Bottom-up stable route sort and table preparation

Proves functional correctness of `routes::merge_pass`, `routes::prepare`, and
`Table::prepare_routes`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Routes

private def RunsSorted (l : List (Usize × fictionet_net.iface.types.Route)) (w : Nat) : Prop :=
  ∀ j : Nat, (sub l (j * w) (min ((j + 1) * w) l.length)).Pairwise entryKeyLe

private theorem runsSorted_one (l : List (Usize × fictionet_net.iface.types.Route)) :
    RunsSorted l 1 := by
  intro j
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  unfold sub at ha hb
  simp at ha hb
  omega

private theorem merge_pass_loop_spec
    (orig routes : Slice (Usize × fictionet_net.iface.types.Route))
    (width len lo : Usize) (step : Nat)
    (hw : 0 < width.val) (hlen_eq : routes.length = len.val) (horig_len : orig.length = len.val)
    (hlo_eq : lo.val = min (step * (2 * width.val)) len.val)
    (hStable : ∀ k, routes.val.filter (fun e => decide (entryKey e = k)) =
                    orig.val.filter (fun e => decide (entryKey e = k)))
    (hDone : ∀ j < step,
      (sub routes.val (j * (2 * width.val)) (min ((j + 1) * (2 * width.val)) len.val)).Pairwise entryKeyLe)
    (hRest : ∀ j, 2 * step ≤ j →
      (sub routes.val (j * width.val) (min ((j + 1) * width.val) len.val)).Pairwise entryKeyLe) :
    ∃ routes', order.merge_pass_loop routes width len lo = ok routes' ∧
      routes'.length = orig.length ∧
      RunsSorted routes'.val (2 * width.val) ∧
      ∀ k, routes'.val.filter (fun e => decide (entryKey e = k)) =
           orig.val.filter (fun e => decide (entryKey e = k)) := by
  have hlen_max : len.val ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;> have := len.hBounds <;>
      simp [Usize.max, Usize.numBits, h] at this ⊢ <;> omega
  generalize hk : len.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing routes lo step with
  | _ k ih =>
    have hrv : routes.val.length = routes.length := rfl
    by_cases hlt : lo.val < len.val
    · have hlt_u : lo < len := hlt
      have hlo_exact : lo.val = step * (2 * width.val) := by omega
      obtain ⟨rem1, hrem1, hrem1v⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := len) (y := lo) (by omega))
      have hrem1_eq : rem1.val = len.val - lo.val := hrem1v.1
      have hmid_spec : ∃ mid : Usize,
          (if rem1 > width then lo + width else ok len) = ok mid ∧
          mid.val = min (lo.val + width.val) len.val := by
        by_cases h1 : width.val < rem1.val
        · have h1u : rem1 > width := h1
          have hadd_le : lo.val + width.val ≤ Usize.max := by omega
          obtain ⟨mid, hmid, hmidv⟩ := Library.ok_of_spec (Usize.add_spec (x := lo) (y := width) hadd_le)
          exact ⟨mid, by simp only [h1u, ↓reduceIte, hmid], by omega⟩
        · have h1u : ¬ (rem1 > width) := h1
          exact ⟨len, by simp only [h1u, ↓reduceIte], by omega⟩
      obtain ⟨mid, hmid, hmid_eq⟩ := hmid_spec
      obtain ⟨rem2, hrem2, hrem2v⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := len) (y := mid) (by omega))
      have hrem2_eq : rem2.val = len.val - mid.val := hrem2v.1
      have hhi_spec : ∃ hi : Usize,
          (if rem2 > width then mid + width else ok len) = ok hi ∧
          hi.val = min (mid.val + width.val) len.val := by
        by_cases h2 : width.val < rem2.val
        · have h2u : rem2 > width := h2
          have hadd_le : mid.val + width.val ≤ Usize.max := by omega
          obtain ⟨hi, hhi, hhiv⟩ := Library.ok_of_spec (Usize.add_spec (x := mid) (y := width) hadd_le)
          exact ⟨hi, by simp only [h2u, ↓reduceIte, hhi], by omega⟩
        · have h2u : ¬ (rem2 > width) := h2
          exact ⟨len, by simp only [h2u, ↓reduceIte], by omega⟩
      obtain ⟨hi, hhi, hhi_eq⟩ := hhi_spec
      have hstep_mul : (step + 1) * (2 * width.val) = step * (2 * width.val) + width.val + width.val := by
        rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_assoc]
      have hhi_step : hi.val = min ((step + 1) * (2 * width.val)) len.val := by omega
      have h2s_eq : 2 * step * width.val = step * (2 * width.val) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      have h2s1_eq : (2 * step + 1) * width.val = step * (2 * width.val) + width.val := by
        rw [Nat.add_mul, Nat.one_mul, h2s_eq]
      have h2s2_eq : (2 * step + 1 + 1) * width.val = (step + 1) * (2 * width.val) := by
        have : 2 * step + 1 + 1 = (step + 1) * 2 := by omega
        rw [this, Nat.mul_assoc]
      by_cases hmh : mid.val < hi.val
      · have hmh_u : mid < hi := hmh
        have hLeft : (sub routes.val lo.val mid.val).Pairwise entryKeyLe := by
          have h := hRest (2 * step) (Nat.le_refl _)
          have h1 : 2 * step * width.val = lo.val := by omega
          have h2 : min ((2 * step + 1) * width.val) len.val = mid.val := by omega
          rwa [h1, h2] at h
        have hRight : (sub routes.val mid.val hi.val).Pairwise entryKeyLe := by
          have h := hRest (2 * step + 1) (by omega)
          have h1 : (2 * step + 1) * width.val = mid.val := by omega
          have h2 : min ((2 * step + 1 + 1) * width.val) len.val = hi.val := by omega
          rwa [h1, h2] at h
        obtain ⟨routes1, hmerge, hlen1, htake1, hdrop1, hss1⟩ :=
          merge_spec routes lo mid hi (by omega) (by omega) (by omega) hLeft hRight
        have hrv1 : routes1.val.length = routes1.length := rfl
        have hStable1 : ∀ k, routes1.val.filter (fun e => decide (entryKey e = k)) =
            orig.val.filter (fun e => decide (entryKey e = k)) := by
          intro k
          rw [← hStable k]
          conv_lhs => rw [list_split_sub routes1.val (lo := lo.val) (hi := hi.val) (by omega) (by omega)]
          conv_rhs => rw [list_split_sub routes.val (lo := lo.val) (hi := hi.val) (by omega) (by omega)]
          rw [htake1, hdrop1, List.filter_append, List.filter_append,
            List.filter_append, List.filter_append, hss1.stable k]
        have hsub_untouched : ∀ a b, (b ≤ lo.val ∨ hi.val ≤ a) → a ≤ b → b ≤ len.val →
            sub routes1.val a b = sub routes.val a b := by
          intro a b hside hab hb
          apply List.ext_getElem
          · rw [sub_length hab (by omega), sub_length hab (by omega)]
          · intro idx hi1 hi2
            have hidx : idx < b - a := by rw [sub_length hab (by omega)] at hi2; omega
            rw [sub_getElem hi1, sub_getElem hi2]
            rcases hside with hbl | hha
            · have h1 := congrArg (fun l => l[a + idx]?) htake1
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
                List.getElem?_eq_getElem (show a + idx < routes1.val.length by omega),
                List.getElem?_eq_getElem (show a + idx < routes.val.length by omega)] at h1
              exact Option.some.inj h1
            · have h1 := congrArg (fun l => l[a + idx - hi.val]?) hdrop1
              rw [List.getElem?_drop, List.getElem?_drop,
                show hi.val + (a + idx - hi.val) = a + idx by omega,
                List.getElem?_eq_getElem (show a + idx < routes1.val.length by omega),
                List.getElem?_eq_getElem (show a + idx < routes.val.length by omega)] at h1
              exact Option.some.inj h1
        have hDone1 : ∀ j < step + 1,
            (sub routes1.val (j * (2 * width.val)) (min ((j + 1) * (2 * width.val)) len.val)).Pairwise
              entryKeyLe := by
          intro j hj
          by_cases hjs : j < step
          · have hle_lo : min ((j + 1) * (2 * width.val)) len.val ≤ lo.val := by
              have : (j + 1) * (2 * width.val) ≤ step * (2 * width.val) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            have ha_le : j * (2 * width.val) ≤ min ((j + 1) * (2 * width.val)) len.val := by
              have : j * (2 * width.val) ≤ (j + 1) * (2 * width.val) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            rw [hsub_untouched _ _ (Or.inl hle_lo) ha_le (Nat.min_le_right _ _)]
            exact hDone j hjs
          · have hjeq : j = step := by omega
            subst j
            rw [← hlo_exact, ← hhi_step]
            exact hss1.isSorted
        have hRest1 : ∀ j, 2 * (step + 1) ≤ j →
            (sub routes1.val (j * width.val) (min ((j + 1) * width.val) len.val)).Pairwise
              entryKeyLe := by
          intro j hj
          by_cases hge_len : len.val ≤ j * width.val
          · have : sub routes1.val (j * width.val) (min ((j + 1) * width.val) len.val) = [] := by
              unfold sub
              rw [List.drop_eq_nil_of_le (by omega), List.take_nil]
            rw [this]; exact List.Pairwise.nil
          · have hhi_le : hi.val ≤ j * width.val := by
              have hmul0 : (step + 1) * (2 * width.val) = (2 * (step + 1)) * width.val := by
                rw [Nat.mul_left_comm, Nat.mul_assoc]
              have hmul : (2 * (step + 1)) * width.val ≤ j * width.val :=
                Nat.mul_le_mul_right _ hj
              omega
            have ha_le : j * width.val ≤ min ((j + 1) * width.val) len.val := by
              have : j * width.val ≤ (j + 1) * width.val := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [hsub_untouched _ _ (Or.inr hhi_le) ha_le (Nat.min_le_right _ _)]
            exact hRest j (by omega)
        obtain ⟨routes', hrec, hrlen, hruns, hst⟩ :=
          ih (len.val - hi.val) (by omega) routes1 hi (step + 1)
            (by omega) hhi_step hStable1 hDone1 hRest1 rfl
        refine ⟨routes', ?_, hrlen, hruns, hst⟩
        rw [order.merge_pass_loop]
        simp only [hlt_u, ↓reduceIte, hrem1, hmid, hrem2, hhi, hmh_u, hmerge, bind_ok]
        exact hrec
      · have hmh_u : ¬ (mid < hi) := hmh
        have hhi_len : hi.val = len.val := by omega
        have hDone1 : ∀ j < step + 1,
            (sub routes.val (j * (2 * width.val)) (min ((j + 1) * (2 * width.val)) len.val)).Pairwise
              entryKeyLe := by
          intro j hj
          by_cases hjs : j < step
          · exact hDone j hjs
          · have hjeq : j = step := by omega
            subst j
            have h := hRest (2 * step) (Nat.le_refl _)
            have h1 : 2 * step * width.val = step * (2 * width.val) := h2s_eq
            have h2 : min ((2 * step + 1) * width.val) len.val =
                min ((step + 1) * (2 * width.val)) len.val := by omega
            rwa [h1, h2] at h
        have hRest1 : ∀ j, 2 * (step + 1) ≤ j →
            (sub routes.val (j * width.val) (min ((j + 1) * width.val) len.val)).Pairwise
              entryKeyLe := fun j hj => hRest j (by omega)
        obtain ⟨routes', hrec, hrlen, hruns, hst⟩ :=
          ih (len.val - hi.val) (by omega) routes hi (step + 1)
            hlen_eq hhi_step hStable hDone1 hRest1 rfl
        refine ⟨routes', ?_, hrlen, hruns, hst⟩
        rw [order.merge_pass_loop]
        simp only [hlt_u, ↓reduceIte, hrem1, hmid, hrem2, hhi, hmh_u, bind_ok]
        exact hrec
    · have hlt_u : ¬ (lo < len) := hlt
      have hlo_len : len.val ≤ step * (2 * width.val) := by omega
      refine ⟨routes, ?_, by omega, ?_, hStable⟩
      · rw [order.merge_pass_loop]; simp only [hlt_u, ↓reduceIte]
      · intro j
        have hrv : routes.val.length = routes.length := rfl
        by_cases hjs : j < step
        · rw [hrv, hlen_eq]; exact hDone j hjs
        · have hge : routes.val.length ≤ j * (2 * width.val) := by
            have : step * (2 * width.val) ≤ j * (2 * width.val) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          have : sub routes.val (j * (2 * width.val))
              (min ((j + 1) * (2 * width.val)) routes.val.length) = [] := by
            unfold sub
            rw [List.drop_eq_nil_of_le hge, List.take_nil]
          rw [this]; exact List.Pairwise.nil

/-- `routes::merge_pass` doubles the sorted run width while preserving every
key-filtered subsequence. -/
theorem merge_pass_spec
    (orig routes : Slice (Usize × fictionet_net.iface.types.Route)) (width : Usize)
    (hw : 0 < width.val) (hlen : routes.length = orig.length)
    (hRuns : RunsSorted routes.val width.val)
    (hStable : ∀ k, routes.val.filter (fun e => decide (entryKey e = k)) =
                    orig.val.filter (fun e => decide (entryKey e = k))) :
    ∃ routes', order.merge_pass routes width = ok routes' ∧
      routes'.length = orig.length ∧
      RunsSorted routes'.val (2 * width.val) ∧
      ∀ k, routes'.val.filter (fun e => decide (entryKey e = k)) =
           orig.val.filter (fun e => decide (entryKey e = k)) := by
  unfold order.merge_pass
  have h0 : (0#usize).val = 0 := by decide
  exact merge_pass_loop_spec orig routes width (Slice.len routes) 0#usize 0 hw
    (Slice.len_val routes).symm (by rw [Slice.len_val]; exact hlen.symm)
    (by simp [h0]) hStable (fun _ hj => by omega)
    (fun j _ => by rw [Slice.len_val]; exact hRuns j)

private theorem prepare_loop_spec
    (orig routes : Slice (Usize × fictionet_net.iface.types.Route)) (len width : Usize)
    (hw : 0 < width.val) (hlen : routes.length = len.val) (horig : orig.length = len.val)
    (hRuns : RunsSorted routes.val width.val)
    (hStable : ∀ k, routes.val.filter (fun e => decide (entryKey e = k)) =
                    orig.val.filter (fun e => decide (entryKey e = k))) :
    ∃ routes', order.prepare_loop routes len width = ok routes' ∧
      routes'.length = orig.length ∧
      StableSorted orig.val routes'.val := by
  generalize hk : len.val - width.val = k
  induction k using Nat.strong_induction_on generalizing routes width with
  | _ k ih =>
    by_cases hlt : width.val < len.val
    · have hlt_u : width < len := by scalar_tac
      obtain ⟨routes1, hpass, hlen1, hRuns1, hStable1⟩ :=
        merge_pass_spec orig routes width hw (by omega) hRuns hStable
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := len) (y := width) (by scalar_tac))
      have hrem_eq : rem.val = len.val - width.val := by scalar_tac
      by_cases hgt : rem.val < width.val
      · have hgt_u : width > rem := by scalar_tac
        have hsorted : routes1.val.Pairwise entryKeyLe := by
          have h0 := hRuns1 0
          rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0
          have hmin : min (2 * width.val) routes1.val.length = routes1.val.length := by
            have : routes1.val.length = routes1.length := rfl
            omega
          rw [hmin, sub_all] at h0
          exact h0
        refine ⟨routes1, ?_, hlen1, ⟨hsorted, hStable1⟩⟩
        rw [order.prepare_loop]
        simp only [hlt_u, ↓reduceIte, hpass, hrem, hgt_u, bind_ok]
      · have hgt_u : ¬ (width > rem) := by scalar_tac
        have hadd_le : width.val + width.val ≤ Usize.max := by
          have hlen_max : len.val ≤ Usize.max := by have := len.hBounds; scalar_tac
          omega
        obtain ⟨width1, hwidth1, hwidth1v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := width) (y := width) hadd_le)
        have hw1_eq : width1.val = 2 * width.val := by
          have : width1.val = width.val + width.val := by scalar_tac
          omega
        obtain ⟨routes', hrec, hlen', hss'⟩ :=
          ih (len.val - width1.val) (by omega) routes1 width1 (by omega)
            (by omega) (by rw [hw1_eq]; exact hRuns1) hStable1 rfl
        refine ⟨routes', ?_, hlen', hss'⟩
        rw [order.prepare_loop]
        simp only [hlt_u, ↓reduceIte, hpass, hrem, hgt_u, hwidth1, bind_ok]
        exact hrec
    · have hlt_u : ¬ (width < len) := by scalar_tac
      have hsorted : routes.val.Pairwise entryKeyLe := by
        have h0 := hRuns 0
        rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0
        have hmin : min width.val routes.val.length = routes.val.length := by
          have : routes.val.length = routes.length := rfl
          omega
        rw [hmin, sub_all] at h0
        exact h0
      refine ⟨routes, ?_, by omega, ⟨hsorted, hStable⟩⟩
      rw [order.prepare_loop]; simp only [hlt_u, ↓reduceIte]

/-- `routes::prepare` stably sorts `routes` in place and returns a matching `RouteIndex`. -/
theorem prepare_spec (routes : Slice (Usize × fictionet_net.iface.types.Route)) :
    ∃ (idx : order.RouteIndex) (routes' : Slice (Usize × fictionet_net.iface.types.Route)),
      order.prepare routes = ok (idx, routes') ∧
      routes'.length = routes.length ∧
      RoutesIndexed routes.val routes'.val idx := by
  have h1 : (1#usize).val = 1 := by decide
  obtain ⟨routes1, hloop, hlen1, hss1⟩ :=
    prepare_loop_spec routes routes (Slice.len routes) 1#usize (by omega)
      (Slice.len_val routes).symm (Slice.len_val routes).symm
      (by rw [h1]; exact runsSorted_one routes.val) (fun _ => rfl)
  obtain ⟨idx, hidx, hmatch⟩ := build_index_spec routes1 hss1.isSorted
  refine ⟨idx, routes1, ?_, hlen1, ⟨hss1, hmatch⟩⟩
  unfold order.prepare
  simp only [hloop, hidx, bind_ok]

/-- `Table::prepare_routes` sorts the table's routes in place, installs the
matching index, and leaves all other fields untouched. -/
theorem table_prepare_routes_spec {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) :
    ∃ t' : table.Table Ports Routes,
      table.Table.prepare_routes portRoom routeRoom t = ok t' ∧
      t'.ports = t.ports ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
      t'.limit = t.limit ∧ t'.identification = t.identification ∧
      RoutesIndexed (routesIn t.routes) (routesIn t'.routes) t'.index := by
  obtain ⟨s, back, hmut, hs_val, hs_len, _, hback⟩ := Room.change_spec hRoutes t.routes
  obtain ⟨idx, s1, hprep, hs1_len, hidx⟩ := prepare_spec s
  refine ⟨{ t with routes := back s1, index := idx }, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · unfold table.Table.prepare_routes
    simp only [hmut, bind_ok, Std.uncurry_apply_pair, hprep]
  · rw [hback s1 hs1_len]
    simpa [hs_val] using hidx

end RouterProofs.Routes
