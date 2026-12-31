import DhcpEngine.Inv.Server

/-! # From calls to runs

`prefix_ok`: when every call from a state the invariant holds in keeps it and
makes a step `ServerRunStepOk` allows (or changes nothing the spec sees),
the trace of every run from such a state is one `Dhcp.ServerRunOk` allows.
`DhcpServerTop` proves the premise, `CallContract`, and
`DhcpServerRestore` that `Builder::build_in` makes such a state. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv

namespace DhcpServerRun

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The arenas' laws. -/
structure Laws (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop where
  bindings : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
    inst.coreconvertAsMutSelf_BindingsSliceBindingInst
  offers : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
    inst.coreconvertAsMutSelf_OffersSliceOfferInst
  declined : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
    inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst
  places : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
    inst.coreconvertAsMutSelf_PlacesSlicePlaceInst
  joined : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
    inst.coreconvertAsMutSelf_JoinedSliceU8Inst

/-- The clock after a call, in milliseconds. Only a `tick` that reports `true` moves it. -/
def clockAfter (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Call → Returned → Nat
  | .tick ms, .ticked true => s.now_ms.val + ms.val
  | _, _ => s.now_ms.val

theorem now_le_clockAfter (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (c : Call)
    (a : Returned) : s.now_ms.val ≤ clockAfter s c a := by
  unfold clockAfter
  split <;> omega

/-- What one call keeps and does: a refused datagram is refused for a
`Refusal`. -/
def CallOk (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (c : Call) (a : Returned)
        (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  Inv inst config s' ∧ s'.now_ms.val = clockAfter s c a ∧
  (∀ payload iface out out', c = .recv payload iface out → a = .received .Refused out' →
    Refusal inst config s payload out) ∧
  match stepOf inst s config c a s' with
  | none => dbOf inst s' config = dbOf inst s config ∧ nowOf s' = nowOf s
  | some r => Dhcp.ServerRunStepOk (selfOf config) (specCfg config) r ∧
      r.db = dbOf inst s config ∧ r.db' = dbOf inst s' config ∧ r.now = nowOf s'

/-- Every call from an invariant state is `CallOk`. -/
def CallContract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop :=
  Laws inst → ∀ config s c a s', Inv inst config s → Called inst s config c a s' →
    CallOk inst config s c a s'

/-- What the first `n` calls of a run keep: the invariant, a trace
`ServerRunOk` allows, whose last step ends where the run is. -/
theorem prefix_ok (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (hc : ∀ s c a s', Inv inst config s → Called inst s config c a s' → CallOk inst config s c a s')
    (st : Nat → server.State M B O D Pl J Po Va Pa Cl Cs Su) (call : Nat → Call)
        (ans : Nat → Returned)
    (h0 : Inv inst config (st 0)) (n : Nat)
    (hcalls : ∀ i < n, Called inst (st i) config (call i) (ans i) (st (i + 1))) :
    Inv inst config (st n) ∧
      Dhcp.ServerRunOk (selfOf config) (specCfg config) (traceOf inst config st call ans n) ∧
      (∀ i < n, ∀ payload iface out out', call i = .recv payload iface out →
        ans i = .received .Refused out' → Refusal inst config (st i) payload out) ∧
      ∀ r ∈ (traceOf inst config st call ans n).getLast?, r.db' = dbOf inst (st n) config ∧
        r.now ≤ nowOf (st n) := by
  induction n with
  | zero =>
    refine ⟨h0, ⟨fun i h => by simp [traceOf] at h, fun i h => by simp [traceOf] at h,
      fun r h => by simp [traceOf] at h⟩, fun i h => absurd h (Nat.not_lt_zero i),
      fun r h => by simp [traceOf] at h⟩
  | succ n ih =>
    obtain ⟨hinv, ⟨hchain, hmono, hall⟩, hrefs, hlast⟩ := ih (fun i hi => hcalls i (by omega))
    obtain ⟨hinv', hclock, hrefn, hstep⟩ := hc _ _ _ _ hinv (hcalls n (by omega))
    have hnow : nowOf (st n) ≤ nowOf (st (n + 1)) :=
      Nat.div_le_div_right (hclock ▸ now_le_clockAfter _ _ _)
    have hrefs' : ∀ i < n + 1, ∀ payload iface out out', call i = .recv payload iface out →
        ans i = .received .Refused out' → Refusal inst config (st i) payload out := by
      intro i hi
      by_cases hin : i < n
      · exact hrefs i hin
      · obtain rfl : i = n := by omega
        exact hrefn
    have htr : traceOf inst config st call ans (n + 1) = traceOf inst config st call ans n ++
        (stepOf inst (st n) config (call n) (ans n) (st (n + 1))).toList := by
      unfold traceOf
      rw [List.range_succ, List.filterMap_append]
      congr 1
    rw [htr]
    cases hs : stepOf inst (st n) config (call n) (ans n) (st (n + 1)) with
    | none =>
      rw [hs] at hstep
      obtain ⟨hdb, hnw⟩ := hstep
      refine ⟨hinv', by simpa using ⟨hchain, hmono, hall⟩, hrefs', ?_⟩
      intro r hr
      simp only [Option.toList_none, List.append_nil] at hr
      obtain ⟨h1, h2⟩ := hlast r hr
      exact ⟨h1.trans hdb.symm, h2.trans (by omega)⟩
    | some r0 =>
      rw [hs] at hstep
      obtain ⟨hok, hdb, hdb', hrn⟩ := hstep
      simp only [Option.toList_some]
      set tr := traceOf inst config st call ans n
      have hget : ∀ i (h : i + 1 = tr.length), tr[i]'(by omega) ∈ tr.getLast? := by
        intro i h
        rw [List.getLast?_eq_getElem?]
        simp [show tr.length - 1 = i by omega]
      have hsplit : ∀ (P : Dhcp.ServerRunStep → Dhcp.ServerRunStep → Prop),
          (∀ i (h : i + 1 < tr.length), P (tr[i]'(by omega)) (tr[i + 1])) →
          (∀ i (h : i + 1 = tr.length), P (tr[i]'(by omega)) r0) →
          ∀ i (h : i + 1 < (tr ++ [r0]).length), P ((tr ++ [r0])[i]'(by omega))
              ((tr ++ [r0])[i + 1]) := by
        intro P hin hend i h
        simp only [List.length_append, List.length_singleton] at h
        rw [List.getElem_append_left (by omega)]
        by_cases hlt : i + 1 < tr.length
        · rw [List.getElem_append_left hlt]; exact hin i hlt
        · have hi' : i + 1 = tr.length := by omega
          have e : (tr ++ [r0])[i + 1]'(by simp; omega) = r0 := by
            rw [List.getElem_append_right (by omega)]; simp [hi']
          rw [e]; exact hend i hi'
      refine ⟨hinv', ⟨?_, ?_, ?_⟩, hrefs', ?_⟩
      · refine hsplit (fun a b => a.db' = b.db) hchain ?_
        intro i hi; rw [hdb]; exact (hlast _ (hget i hi)).1
      · refine hsplit (fun a b => a.now ≤ b.now) hmono ?_
        intro i hi; have := (hlast _ (hget i hi)).2; omega
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | hr
        · exact hall r hr
        · subst hr; exact hok
      · intro r hr
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq] at hr
        subst hr
        exact ⟨hdb', le_of_eq hrn⟩

end DhcpServerRun
