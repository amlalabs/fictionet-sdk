import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseReopen

theorem mem_entries_of_entry {M : Type} {xs : List (Ev M)} {e : Entry M}
    (h : Ev.entry e ∈ xs) : e ∈ entries xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self ..
    · cases x with
      | entry _ => exact List.mem_cons_of_mem _ (ih hrest)
      | dropped _ _ _ => exact ih hrest
      | reset _ _ _ => exact List.mem_cons_of_mem _ (ih hrest)
      | rebuilt _ => exact List.mem_cons_of_mem _ (ih hrest)

/-- A rebuilt entry of a log is one of its entries. -/
theorem mem_entries_of_rebuilt {M : Type} {xs : List (Ev M)} {e : Entry M}
    (h : Ev.rebuilt e ∈ xs) : e ∈ entries xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | hrest
    · exact List.mem_cons_self ..
    · cases x with
      | entry _ => exact List.mem_cons_of_mem _ (ih hrest)
      | dropped _ _ _ => exact ih hrest
      | reset _ _ _ => exact List.mem_cons_of_mem _ (ih hrest)
      | rebuilt _ => exact List.mem_cons_of_mem _ (ih hrest)

/-- An event of a log's projection comes from an entry of the log, logged as
an entry or rebuilt (RFC 4987 3.6). -/
theorem mem_proj_entries {M : Type} {xs : List (Ev M)} {ev : Event}
    (h : ev ∈ proj (entries xs)) :
    ∃ en : Entry M, ∃ x ∈ xs, (x = Ev.entry en ∨ x = Ev.rebuilt en) ∧ en.event? = some ev := by
  obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp h
  suffices ∀ ys : List (Ev M), en ∈ entries ys → ∃ x ∈ ys, (x = Ev.entry en ∨ x = Ev.rebuilt en) from
    (this xs hen).elim fun x hx => ⟨en, x, hx.1, hx.2, hpr⟩
  intro ys
  induction ys with
  | nil => intro h0; cases h0
  | cons x rest ih =>
    intro h0
    cases x with
    | entry e0 =>
      simp only [entries, List.mem_cons] at h0
      rcases h0 with rfl | hrest
      · exact ⟨_, List.mem_cons_self .., Or.inl rfl⟩
      · obtain ⟨y, hy, hs⟩ := ih hrest; exact ⟨y, List.mem_cons_of_mem _ hy, hs⟩
    | dropped _ _ _ =>
      obtain ⟨y, hy, hs⟩ := ih h0; exact ⟨y, List.mem_cons_of_mem _ hy, hs⟩
    | reset _ _ _ =>
      simp only [entries, List.mem_cons] at h0
      rcases h0 with rfl | hrest
      · simp [Entry.event?] at hpr
      · obtain ⟨y, hy, hs⟩ := ih hrest; exact ⟨y, List.mem_cons_of_mem _ hy, hs⟩
    | rebuilt e0 =>
      simp only [entries, List.mem_cons] at h0
      rcases h0 with rfl | hrest
      · exact ⟨_, List.mem_cons_self .., Or.inr rfl⟩
      · obtain ⟨y, hy, hs⟩ := ih hrest; exact ⟨y, List.mem_cons_of_mem _ hy, hs⟩

private theorem mem_of_mem_take {α : Type} {xs : List α} {n : Nat} {x : α} (h : x ∈ xs.take n) :
    x ∈ xs := by
  have : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  rw [this]; exact List.mem_append_left _ h

theorem peerSyn_none_of_phase_start {a : Agreed} {p : List Event}
    (h : phase a p = .start) : peerSyn p = none ∧ ourSyns p = [] := by
  unfold phase at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i h1 h2 h3
        constructor
        · cases hps : peerSyn p with
          | none => rfl
          | some _ => simp [hps] at h2
        · cases hos : ourSyns p with
          | nil => rfl
          | cons _ _ => simp [hos] at h3
      · cases h

private theorem peerSyn_none_prefix {p₁ p₂ : List Event}
    (h : peerSyn (p₁ ++ p₂) = none) : peerSyn p₁ = none := by
  unfold peerSyn at h ⊢
  rw [show rxs (p₁ ++ p₂) = rxs p₁ ++ rxs p₂ by simp [rxs, List.filterMap_append, Event.rx?]] at h
  rw [List.find?_append] at h
  cases hf : (rxs p₁).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rfl
  | some _ => simp [hf] at h

private theorem ourSyns_nil_prefix {p₁ p₂ : List Event}
    (h : ourSyns (p₁ ++ p₂) = []) : ourSyns p₁ = [] := by
  unfold ourSyns at h ⊢
  rw [show txs (p₁ ++ p₂) = txs p₁ ++ txs p₂ by simp [txs, List.filterMap_append, Event.tx?]] at h
  rw [List.map_append, List.filter_append, List.append_eq_nil_iff] at h
  exact h.1

theorem phase_start_prefix {a : Agreed} {p₁ p₂ : List Event}
    (h : phase a (p₁ ++ p₂) = .start) : phase a p₁ = .start := by
  obtain ⟨hps, hos⟩ := peerSyn_none_of_phase_start h
  have hps1 := peerSyn_none_prefix hps
  have hos1 := ourSyns_nil_prefix hos
  have hest : established a p₁ = false := by
    unfold established; rw [hps1]; rfl
  unfold phase
  simp [hest, hps1, hos1]

/-! ## Walking `Linked`, `PairsLinked`, `IncReopens`, and locating events in `subLog` -/

theorem linked_walk {M : Type} :
    ∀ (before : Option (Conn M)) (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      Linked before (xs.map Inc.toConn) →
      xs[j]? = some x → xs[j + 1]? = some y →
      ∃ bf, Follows bf x.toConn y.toConn ∧
        (j = 0 → bf = before) ∧
        (∀ k, j = k + 1 → ∃ z, xs[k]? = some z ∧ bf = some z.toConn) := by
  intro before xs
  induction xs generalizing before with
  | nil => intro j _ _ _ h; simp at h
  | cons a rest ihx =>
    intro j x y hl hx hy
    cases rest with
    | nil => cases j <;> simp at hy
    | cons d ds =>
      simp only [List.map_cons, Linked] at hl
      cases j with
      | zero =>
        simp at hx hy; subst hx hy
        exact ⟨before, hl.1, (fun _ => rfl), (fun _ h => by cases h)⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hx hy
        obtain ⟨bf, h1, h2, h3⟩ := ihx (some a.toConn) j' x y hl.2 hx hy
        refine ⟨bf, h1, (fun h => by cases h), fun k hk => ?_⟩
        cases hk
        cases j' with
        | zero => exact ⟨a, rfl, h2 rfl⟩
        | succ k' => exact h3 k' rfl

theorem pairsLinked_walk {M : Type} :
    ∀ (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      PairsLinked xs → xs[j]? = some x → xs[j + 1]? = some y →
      y.pair = x.pair ∨ ((y.start = .listen ∨ y.start = .fresh) ∧ y.own ≠ []) := by
  intro xs
  induction xs with
  | nil => intro j _ _ _ h; simp at h
  | cons a rest ihp =>
    intro j x y hp hx hy
    cases rest with
    | nil => cases j <;> simp at hy
    | cons d ds =>
      simp only [PairsLinked] at hp
      cases j with
      | zero => simp at hx hy; subst hx hy; exact hp.1
      | succ j' => exact ihp j' x y hp.2 hx hy

theorem incReopens_walk {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} :
    ∀ (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      IncReopens cfgOf secret tolPpm xs → xs[j]? = some x → xs[j + 1]? = some y →
      y.start = .reopened → ∀ net, network x.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm x.agreed x.proto y.agreed y.proto
          (proj (entries (resumedOwn ((xs.drop (j + 2)).map Inc.toConn)))) := by
  intro xs
  induction xs with
  | nil => intro j _ _ _ h; simp at h
  | cons a rest ihr =>
    intro j x y hr hx hy
    cases rest with
    | nil => cases j <;> simp at hy
    | cons d ds =>
      simp only [IncReopens] at hr
      cases j with
      | zero =>
        simp at hx hy; subst hx hy
        exact hr.1
      | succ j' =>
        exact ihr j' x y hr.2 hx hy

theorem ev_ends_of_mem_own {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged M)} {cs : List (Inc M)}
    {staleOffer : Inc M → Nat → List (Option Bool)} {handedOff : Inc M → Bool}
    (hrec : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff) :
    ∀ c ∈ cs, ∀ e ∈ c.own, ∀ lp rp la, e.ends = some (lp, rp, la) →
      lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address := by
  obtain ⟨-, -, -, -, -, hflat, -, htag, -⟩ := hrec
  suffices ∀ (k : Nat) (xs : List (Inc M)),
      (∀ i < ((xs.map fun c => c.own).flatten).length,
        ∃ x, log[k + i]? = some x ∧
          x.ev = (((xs.map fun c => c.own).flatten)[i]?).getD (.entry (.user 0 .close)) ∧
          ∃ c, incAt xs i = some c ∧ TagOk c.pair x) →
      ∀ c ∈ xs, ∀ e ∈ c.own, ∀ lp rp la, e.ends = some (lp, rp, la) →
        lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address by
    refine this 0 cs (fun i hi => ?_)
    have hlen : log.length = ((cs.map fun c => c.own).flatten).length := by
      have := congrArg List.length hflat; simpa using this
    have hilt : i < log.length := by omega
    obtain ⟨x, hx⟩ : ∃ x, log[i]? = some x := ⟨log[i]'hilt, List.getElem?_eq_getElem hilt⟩
    obtain ⟨c, hinc, htok⟩ := htag i x hx
    have hmap : (log.map Tagged.ev)[i]? = some x.ev := by simp [List.getElem?_map, hx]
    rw [hflat] at hmap
    exact ⟨x, by simpa using hx, by simp [hmap], c, hinc, htok⟩
  intro k xs
  induction xs generalizing k with
  | nil => intro _ _ hc; cases hc
  | cons d rest ih =>
    intro h c hc e he lp rp la hends
    rw [List.mem_cons] at hc
    rcases hc with rfl | hrest
    · obtain ⟨j, hje⟩ := List.mem_iff_getElem?.mp he
      have hj : j < c.own.length := (List.getElem?_eq_some_iff.mp hje).1
      have hj' : j < ((c :: rest).map fun c => c.own).flatten.length := by
        simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      obtain ⟨x, _, hxe, c0, hinc0, htok⟩ := h j hj'
      have hc0 : c0 = c := by
        simp only [incAt, hj, ↓reduceIte, Option.some.injEq] at hinc0
        exact hinc0.symm
      have hflat_j : (((c :: rest).map fun c => c.own).flatten)[j]? = some e := by
        simp only [List.map_cons, List.flatten_cons]
        rw [List.getElem?_append_left hj]; exact hje
      rw [hflat_j] at hxe
      simp only [Option.getD_some] at hxe
      rw [← hxe] at hends
      rw [← hc0]
      exact htok.2.2.1 lp rp la hends
    · refine ih (k + d.own.length) (fun i hi => ?_) c hrest e he lp rp la hends
      have hi' : d.own.length + i < ((d :: rest).map fun c => c.own).flatten.length := by
        simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
      obtain ⟨x, hx, hxe, c0, hinc0, htok⟩ := h (d.own.length + i) hi'
      have hinc1 : incAt rest i = some c0 := by
        simp only [incAt] at hinc0
        have hnot : ¬ (d.own.length + i < d.own.length) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hinc0
        exact hinc0
      have hflat_i : (((d :: rest).map fun c => c.own).flatten)[d.own.length + i]? =
          ((rest.map fun c => c.own).flatten)[i]? := by
        simp only [List.map_cons, List.flatten_cons]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [hflat_i] at hxe
      exact ⟨x, by rwa [← Nat.add_assoc] at hx, hxe, c0, hinc1, htok⟩

theorem phase_start_of_peerSyn_none_ourSyns_nil (a : Agreed) (p : List Event)
    (hps : peerSyn p = none) (hos : ourSyns p = []) :
    phase a p = .start := by
  unfold phase established
  simp [hps, hos]

theorem phase_startPrefix_start {M : Type} (a : Agreed) (l : List (Ev M)) :
    phase a (proj (entries (startPrefix a l))) = .start := by
  unfold startPrefix
  set flt := (List.range (l.length + 1)).filter
    (fun n => phase a (proj (entries (l.take n))) == .start)
  cases hgl : flt.getLast? with
  | none =>
    simp only [Option.getD_none, List.take_zero]
    exact phase_start_of_peerSyn_none_ourSyns_nil a [] rfl rfl
  | some n0 =>
    simp only [Option.getD_some]
    have hmem_flt := List.mem_filter.mp (List.mem_of_getLast? hgl)
    exact eq_of_beq hmem_flt.2

theorem phase_ne_start_of_reopen_last {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event} {x : Rx}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hlast : p.getLast? = some (.received x))
    (hreop : x.d.action = .reopen) :
    phase a p ≠ .start := by
  obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp hlast
  have hmem : (pre, Event.received x) ∈ withPrefix p := by
    rw [hp, withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hevok := hvu.2.2.2.2.2.2.2.2.2.2 (pre, .received x) hmem
  have hx_act := hevok.received_action
  have hnot_disc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false := by
    by_contra hdisc
    have hdt : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = true := by
      cases h0 : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) with
      | true => rfl
      | false => exact absurd h0 hdisc
    simp only [hdt, ↓reduceIte] at hx_act
    rw [hreop] at hx_act; cases hx_act
  simp only [hnot_disc, Bool.false_eq_true, ↓reduceIte] at hx_act
  unfold ActionOk at hx_act
  intro hst
  have hph_pre : phase a pre = .start := by
    rw [hp] at hst; exact phase_start_prefix hst
  simp only [hph_pre, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx_act
  rw [hreop] at hx_act
  simp at hx_act
  cases h0 : x.seg.header.flags.rst <;> simp [h0] at hx_act

end TcpLayerTopCloseReopen
