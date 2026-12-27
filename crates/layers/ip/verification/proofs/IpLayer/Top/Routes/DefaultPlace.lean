import FictionetLayerIp
import IpLayer.Top.Routes.Tried

/-! # The place of the default route in use

`routes.default4` and `routes.default6` give it, or the number of rows when no default route is live. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

/-- An IPv4 default route in force at `now`. -/
abbrev liveDefault4 (now : Nat) (row : routes.Route4) : Bool :=
  decide (row.prefix_len = 0#u8 ∧ row.gateway ≠ 0#u32 ∧ now < row.expires_at.val)

/-- An IPv6 default route in force at `now`. -/
abbrev liveDefault6 (now : Nat) (row : routes.Route6) : Bool :=
  decide (row.prefix_len = 0#u8 ∧ row.gateway ≠ 0#u128 ∧ now < row.expires_at.val)

private theorem default4_loop_spec (table : Slice routes.Route4) (first : Usize) (now : U64) (limit used read : Usize)
    (bound : limit.val ≤ table.length) (reached : read.val ≤ limit.val)
    (so_far : Scanned (liveDefault4 now.val) first.val (table.val.take limit.val) read.val used.val) :
    routes.default4_loop table first now limit used read ⦃ place =>
      Scanned (liveDefault4 now.val) first.val (table.val.take limit.val) limit.val place.val ⦄ := by
  have length : (table.val.take limit.val).length = limit.val := by simp; scalar_tac
  rw [routes.default4_loop]
  by_cases more : read < limit
  · simp only [more, ↓reduceIte]
    step as ⟨row, here⟩
    have next := so_far.next (row := row) (by
      rw [List.getElem?_take_of_lt (by scalar_tac), here]; exact List.getElem?_eq_getElem _)
    rw [length] at next
    have sooner : ((((row.expires_at > now) && (row.prefix_len = 0#u8)) && (row.gateway != 0#u32)) &&
          ((used = limit) || ((used < first) && (read >= first)))) = true ↔
        liveDefault4 now.val row = true ∧ (used.val = limit.val ∨ used.val < first.val ∧ first.val ≤ read.val) := by
      rw [Bool.and_eq_true, ← UScalar.eq_equiv]
      simp [liveDefault4, and_comm, and_left_comm]
    simp only [sooner, ← apply_ite ok, bind_ok]
    step as ⟨later, is⟩
    exact default4_loop_spec table first now limit _ later bound (by scalar_tac) (by rw [is, apply_ite UScalar.val]; exact next)
  · simp only [more, ↓reduceIte, WP.spec_ok]
    rw [show limit.val = read.val by scalar_tac] at so_far ⊢; exact so_far
termination_by limit.val - read.val
decreasing_by scalar_tac

/-- `routes.default4` gives the place of the default route in use among the first `len` rows. -/
theorem default4_spec (table : Slice routes.Route4) (len first : Usize) (now : U64) :
    routes.default4 table len first now ⦃ place =>
      let rows := table.val.take len.val
      place.val = rows.length ∧ (∀ row ∈ rows, liveDefault4 now.val row = false) ∨
        InUse (liveDefault4 now.val) first.val rows place.val ⦄ := by
  have limit : (if len < Slice.len table then ok len else ok (Slice.len table)) ⦃ limit =>
      limit.val = (table.val.take len.val).length ∧ table.val.take limit.val = table.val.take len.val ⦄ := by
    split <;> simp <;> scalar_tac
  unfold routes.default4
  step with limit as ⟨limit, length, same⟩
  have scan := default4_loop_spec table first now limit limit 0#usize (by scalar_tac) (by simp)
    (.inl ⟨by rw [same, length], by simp⟩)
  rw [same, length] at scan
  simpa only [Scanned, List.take_length] using scan

/-- `routes.pass_default4`: past the default route in use if it goes through `router`, else no move. -/
theorem pass_default4_spec (table : Slice routes.Route4) (len first : Usize) (router : U32) (now : U64) :
    routes.pass_default4 table len first router now ⦃ next =>
      next.val = passedDefault (liveDefault4 now.val) (fun row => decide (row.gateway = router)) first.val
        (table.val.take len.val) ⦄ := by
  unfold routes.pass_default4 passedDefault
  step with default4_spec as ⟨place, used⟩
  rcases used with ⟨none_, nothing⟩ | used
  · have : ¬ (place < len ∧ place < Slice.len table) := by scalar_tac
    rw [defaultInUse_none nothing]
    split <;> [split; skip] <;> simp_all
  · obtain ⟨row, at_, -⟩ := used.is_live
    obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
    have within : place.val < len.val ∧ place.val < table.length := by
      rw [List.length_take] at inside; scalar_tac
    rw [List.getElem_take] at is
    simp only [show place < len from within.1, show place < Slice.len table by scalar_tac, ↓reduceIte, used.is_default, at_]
    step as ⟨got, isGot⟩
    split
    · step as ⟨next, isNext⟩
      simp_all
    · simp_all

private theorem default6_loop_spec (table : Slice routes.Route6) (first : Usize) (now : U64) (limit used read : Usize)
    (bound : limit.val ≤ table.length) (reached : read.val ≤ limit.val)
    (so_far : Scanned (liveDefault6 now.val) first.val (table.val.take limit.val) read.val used.val) :
    routes.default6_loop table first now limit used read ⦃ place =>
      Scanned (liveDefault6 now.val) first.val (table.val.take limit.val) limit.val place.val ⦄ := by
  have length : (table.val.take limit.val).length = limit.val := by simp; scalar_tac
  rw [routes.default6_loop]
  by_cases more : read < limit
  · simp only [more, ↓reduceIte]
    step as ⟨row, here⟩
    have next := so_far.next (row := row) (by
      rw [List.getElem?_take_of_lt (by scalar_tac), here]; exact List.getElem?_eq_getElem _)
    rw [length] at next
    have sooner : ((((row.expires_at > now) && (row.prefix_len = 0#u8)) && (row.gateway != 0#u128)) &&
          ((used = limit) || ((used < first) && (read >= first)))) = true ↔
        liveDefault6 now.val row = true ∧ (used.val = limit.val ∨ used.val < first.val ∧ first.val ≤ read.val) := by
      rw [Bool.and_eq_true, ← UScalar.eq_equiv]
      simp [liveDefault6, and_comm, and_left_comm]
    simp only [sooner, ← apply_ite ok, bind_ok]
    step as ⟨later, is⟩
    exact default6_loop_spec table first now limit _ later bound (by scalar_tac) (by rw [is, apply_ite UScalar.val]; exact next)
  · simp only [more, ↓reduceIte, WP.spec_ok]
    rw [show limit.val = read.val by scalar_tac] at so_far ⊢; exact so_far
termination_by limit.val - read.val
decreasing_by scalar_tac

/-- `routes.default6` gives the place of the default route in use among the first `len` rows. -/
theorem default6_spec (table : Slice routes.Route6) (len first : Usize) (now : U64) :
    routes.default6 table len first now ⦃ place =>
      let rows := table.val.take len.val
      place.val = rows.length ∧ (∀ row ∈ rows, liveDefault6 now.val row = false) ∨
        InUse (liveDefault6 now.val) first.val rows place.val ⦄ := by
  have limit : (if len < Slice.len table then ok len else ok (Slice.len table)) ⦃ limit =>
      limit.val = (table.val.take len.val).length ∧ table.val.take limit.val = table.val.take len.val ⦄ := by
    split <;> simp <;> scalar_tac
  unfold routes.default6
  step with limit as ⟨limit, length, same⟩
  have scan := default6_loop_spec table first now limit limit 0#usize (by scalar_tac) (by simp)
    (.inl ⟨by rw [same, length], by simp⟩)
  rw [same, length] at scan
  simpa only [Scanned, List.take_length] using scan

/-- `routes.pass_default6`: past the default route in use if it goes through `router`, else no move. -/
theorem pass_default6_spec (table : Slice routes.Route6) (len first : Usize) (router : U128) (now : U64) :
    routes.pass_default6 table len first router now ⦃ next =>
      next.val = passedDefault (liveDefault6 now.val) (fun row => decide (row.gateway = router)) first.val
        (table.val.take len.val) ⦄ := by
  unfold routes.pass_default6 passedDefault
  step with default6_spec as ⟨place, used⟩
  rcases used with ⟨none_, nothing⟩ | used
  · have : ¬ (place < len ∧ place < Slice.len table) := by scalar_tac
    rw [defaultInUse_none nothing]
    split <;> [split; skip] <;> simp_all
  · obtain ⟨row, at_, -⟩ := used.is_live
    obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
    have within : place.val < len.val ∧ place.val < table.length := by
      rw [List.length_take] at inside; scalar_tac
    rw [List.getElem_take] at is
    simp only [show place < len from within.1, show place < Slice.len table by scalar_tac, ↓reduceIte, used.is_default, at_]
    step as ⟨got, isGot⟩
    split
    · step as ⟨next, isNext⟩
      simp_all
    · simp_all

end IpLayerTop
