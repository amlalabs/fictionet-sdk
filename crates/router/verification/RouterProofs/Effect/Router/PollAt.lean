import FictionetRouter.Groups.router_Router_poll_at_loop
import FictionetRouterCounted.router_Router_poll_at_loop
import CoreProofs.Lemmas.Loop.For
import CoreProofs.Clock
import RouterAcceptance.Native

/-! # Totality, minimum characterization, and device independence of `poll_at`

`poll_at_loop` computes the minimum of `earliest` and every active port's
`Used.next_poll`. `poll_at` always returns without panicking whenever every
active port's `Used.next_poll` returns and `portRoom.all` returns, and makes
no device call (`RouterAccept.Alone`). -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

private theorem from_millis_ok (millis : I64) :
    ∃ inst, fictionet_stack.time.Instant.from_millis millis = ok inst := by
  unfold fictionet_stack.time.Instant.from_millis fictionet_stack.time.mul_i64
  simp only [lift, Std.bind_ok]
  cases millis.checked_mul 1000#i64 with
  | none => dsimp only; split <;> exact ⟨_, by simp only [Std.bind_ok]; rfl⟩
  | some _ => dsimp only; exact ⟨_, by simp only [Std.bind_ok]; rfl⟩

theorem poll_at_loop_ok {D : Type} (ports : Slice (interface.Port D))
    (earliest : U64) («at» : Usize)
    (hnp : ∀ (k : Nat) (p : interface.Port D) (used : interface.Used D), «at».val ≤ k → k < ports.length →
      ports.val[k]? = some p → p.used = some used → ∃ w, interface.Used.next_poll used = ok w) :
    ∃ res, router.Router.poll_at_loop ports earliest «at» = ok res ∧
      res.val ≤ earliest.val ∧
      (∀ (k : Nat) (p : interface.Port D) (used : interface.Used D) (w : U64), «at».val ≤ k → k < ports.length →
        ports.val[k]? = some p → p.used = some used →
        interface.Used.next_poll used = ok w → res.val ≤ w.val) ∧
      (res = earliest ∨ ∃ (k : Nat) (p : interface.Port D) (used : interface.Used D), «at».val ≤ k ∧ k < ports.length ∧
        ports.val[k]? = some p ∧ p.used = some used ∧ interface.Used.next_poll used = ok res) := by
  generalize hk : ports.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing earliest «at» with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_at_loop.eq_def]
    by_cases hlt : «at» < Slice.len ports
    · rw [ite_eq_left hlt]
      have hatLt : «at».val < ports.length := by
        have h1 : «at».val < (Slice.len ports).val := hlt
        have h2 : (Slice.len ports).val = ports.length := by simp [Slice.len]
        omega
      obtain ⟨p, hp, hpeq⟩ := Library.ok_of_spec (Slice.index_usize_spec ports «at» hatLt)
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next «at» (Slice.len ports) hlt
      rw [hp, Std.bind_ok]
      cases hu : p.used with
      | none =>
        simp only [Std.bind_ok, hat1]
        obtain ⟨res, hloop, hleE, hleAll, hsrc⟩ := ih (ports.length - at1.val) (by omega) earliest at1
          (fun k' p' used hge hk' hget hu' => hnp k' p' used (by omega) hk' hget hu') rfl
        refine ⟨res, hloop, hleE, fun k' p' used w hge hk' hget hu' hcall => ?_, ?_⟩
        · by_cases heq : k' = «at».val
          · subst heq
            rw [List.getElem?_eq_getElem hatLt, ← hpeq] at hget
            obtain rfl := Option.some.inj hget
            rw [hu] at hu'; cases hu'
          · exact hleAll k' p' used w (by omega) hk' hget hu' hcall
        · rcases hsrc with rfl | ⟨k', p', used, hge, hk', hget, hu', hcall⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨k', p', used, by omega, hk', hget, hu', hcall⟩
      | some used =>
        obtain ⟨w, hw⟩ := hnp «at».val p used (Nat.le_refl _) hatLt
          (by rw [List.getElem?_eq_getElem hatLt, ← hpeq]) hu
        simp only [hw, Std.bind_ok, hat1]
        set e1 : U64 := core.cmp.impls.OrdU64.min earliest w
        have he1_le_e : e1.val ≤ earliest.val := by
          simp only [e1, core.cmp.impls.OrdU64.min]; split <;> scalar_tac
        have he1_le_w : e1.val ≤ w.val := by
          simp only [e1, core.cmp.impls.OrdU64.min]; split <;> scalar_tac
        have he1_eq : e1 = earliest ∨ e1 = w := by
          simp only [e1, core.cmp.impls.OrdU64.min]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
        obtain ⟨res, hloop, hleE1, hleAll, hsrc⟩ := ih (ports.length - at1.val) (by omega) e1 at1
          (fun k' p' u' hge hk' hget hu' => hnp k' p' u' (by omega) hk' hget hu') rfl
        refine ⟨res, hloop, Nat.le_trans hleE1 he1_le_e, fun k' p' u' w' hge hk' hget hu' hcall => ?_, ?_⟩
        · by_cases heq : k' = «at».val
          · subst heq
            rw [List.getElem?_eq_getElem hatLt, ← hpeq] at hget
            obtain rfl := Option.some.inj hget
            rw [hu] at hu'
            obtain rfl := Option.some.inj hu'
            obtain rfl := Library.ok_inj (hw.symm.trans hcall)
            exact Nat.le_trans hleE1 he1_le_w
          · exact hleAll k' p' u' w' (by omega) hk' hget hu' hcall
        · rcases hsrc with rfl | ⟨k', p', u', hge, hk', hget, hu', hcall⟩
          · rcases he1_eq with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨«at».val, p, used, Nat.le_refl _, hatLt,
                by rw [List.getElem?_eq_getElem hatLt, ← hpeq], hu, h2 ▸ hw⟩
          · exact Or.inr ⟨k', p', u', by omega, hk', hget, hu', hcall⟩
    · rw [ite_eq_right hlt]
      have hge : ports.length ≤ «at».val := by
        have h1 : ¬ «at».val < (Slice.len ports).val := hlt
        have h2 : (Slice.len ports).val = ports.length := by simp [Slice.len]
        omega
      exact ⟨earliest, rfl, Nat.le_refl _, fun k' _ _ _ h1 h2 => by omega, Or.inl rfl⟩

theorem poll_at_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    (hports : ∃ s, portRoom.all self.table.ports = ok s ∧
      ∀ p ∈ s.val, ∀ used, p.used = some used → ∃ w, interface.Used.next_poll used = ok w) :
    ∃ res, router.Router.poll_at portRoom routeRoom slotRoom rule dev self now = ok res := by
  unfold router.Router.poll_at
  obtain ⟨s, hs, hnp⟩ := hports
  rw [hs, Std.bind_ok]
  obtain ⟨earliest, hloop, _, _, _⟩ := poll_at_loop_ok s core.num.U64.MAX 0#usize
    (fun k p used _ hk hget hu => hnp p (List.mem_of_getElem? hget) used hu)
  rw [hloop, Std.bind_ok]
  have hlast : ∃ lastMs : U64, router.LAST_MS = ok lastMs := by
    unfold router.LAST_MS
    obtain ⟨q, hq, _⟩ := Library.ok_of_spec
      (I64.div_spec (x := core.num.I64.MAX) (y := 1000#i64) (by decide)
        (by simp [core.num.I64.MAX, I64.rMax, I64.min, I64.numBits]))
    exact ⟨IScalar.hcast .U64 q, by rw [hq, Std.bind_ok]⟩
  obtain ⟨lastMs, hlastEq⟩ := hlast
  rw [hlastEq, Std.bind_ok]
  by_cases hgt : earliest > lastMs
  · rw [ite_eq_left hgt]
    exact ⟨none, rfl⟩
  · rw [ite_eq_right hgt]
    obtain ⟨ms, hms, _⟩ := CoreClock.micros_to_ms_spec now.micros
    simp only [fictionet_stack.time.Instant.total_micros, hms, Std.bind_ok]
    by_cases hle : earliest <= ms
    · rw [ite_eq_left hle]
      exact ⟨some now, rfl⟩
    · rw [ite_eq_right hle]
      simp only [lift, Std.bind_ok]
      obtain ⟨inst, hinst⟩ := from_millis_ok (UScalar.hcast .I64 earliest)
      exact ⟨some inst, by simp [hinst]⟩

theorem poll_at_alone {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    (now : RouterAccept.Instant) {res : Option RouterAccept.Instant} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.poll_at portRoom routeRoom slotRoom rule d0 self now).run = ok (res, steps)) :
    RouterAccept.Alone (Counted.router.Router.poll_at portRoom routeRoom slotRoom rule · self now) res steps := by
  intro any
  unfold Counted.router.Router.poll_at at h ⊢
  exact h

end RouterProofs.Effect.Router
