import RouterProofs.Top.BridgePlacesEmitWork
import RouterProofs.Top.BridgePlacesPoll
import FictionetLayerLinkCounted.discovery_Link_dad_timer
import FictionetLayerLinkCounted.discovery_Link_forget6
import FictionetLayerLinkCounted.discovery_Link_drop_owed_na_to_loop
import FictionetLayerLinkCounted.discovery_Link_resolve_owed_na_loop
import LinkWork.Loops.UnheldSearch
import LinkWork.Loops.RingScan
import LinkWork.Loops.RingUpdate
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Elapsed

/-! # Router `RouterLink` timer potentials and leaf maintenance steps

Defines `sumFin`, array slice-access helpers, `places_timers_nd_place_spec`, the
amortized potentials `timerPot` and `owedSupply`, the send-own counters
(`dadReadyCount`, `nsPendingCount`, `rsReadyCount`, `arpWantedCount`), and
leaf work/state steps for `pop_owed`, `drop_owed_na_to`, `resolve_owed_na`,
`dad_timer`, and `forget6`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLink PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Finite sums and `Array` slice-access helpers -/

/-- Sum of `f 0 + ... + f (n - 1)`. -/
def sumFin (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumFin f n + f n

theorem sumFin_congr {f g : Nat → Nat} : ∀ n, (∀ j < n, f j = g j) → sumFin f n = sumFin g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumFin, sumFin_congr n (fun j hj => h j (by omega)), h n (by omega)]

theorem sumFin_mono {f g : Nat → Nat} : ∀ n, (∀ j < n, f j ≤ g j) → sumFin f n ≤ sumFin g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have := sumFin_mono n (fun j hj => h j (by omega)); have := h n (by omega)
    simp only [sumFin]; omega

theorem sumFin_le_const {f : Nat → Nat} {c : Nat} :
    ∀ n, (∀ j < n, f j ≤ c) → sumFin f n ≤ n * c
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have := sumFin_le_const n (fun j hj => h j (by omega)); have := h n (by omega)
    simp only [sumFin, Nat.add_mul, Nat.one_mul]; omega

theorem sumFin_update_eq (f f' : Nat → Nat) (i : Nat) :
    ∀ n, i < n → (∀ j < n, j ≠ i → f' j = f j) →
      sumFin f' n + f i = sumFin f n + f' i
  | 0, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, hi, hother => by
    simp only [sumFin]
    by_cases hni : n = i
    · subst hni
      rw [sumFin_congr n (fun j hj => hother j (by omega) (by omega))]
      omega
    · have ih := sumFin_update_eq f f' i n (by omega) (fun j hj hne => hother j (by omega) hne)
      have hn := hother n (by omega) hni
      omega

theorem places_array_read_inv {α : Type} {n : Usize} {a : Std.Array α n}
    {s : Slice α} {i : Usize} {x : α}
    (href : Array.Insts.CoreConvertAsRefSlice.as_ref a = ok s)
    (hidx : Slice.index_usize s i = ok x) :
    i.val < n.val ∧ a.val[i.val]? = some x := by
  rw [LinkLayerState.array_as_ref_eq] at href
  obtain rfl := Library.ok_inj href
  unfold Slice.index_usize at hidx
  split at hidx
  · simp at hidx
  · rename_i v hget
    obtain rfl := Library.ok_inj hidx
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    simp only [Array.val_to_slice, a.property] at hlt
    exact ⟨hlt, by simpa [Array.val_to_slice] using hget⟩

theorem places_array_update_inv {α : Type} {n : Usize} {a : Std.Array α n}
    {s s1 : Slice α} {back : Slice α → Std.Array α n} {i : Usize} {x : α}
    (hmut : Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (s, back))
    (hupd : Slice.update s i x = ok s1) :
    i.val < n.val ∧ (back s1).val = a.val.set i.val x := by
  rw [LinkLayerState.array_as_mut_eq] at hmut
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  unfold Slice.update at hupd
  split at hupd
  · simp at hupd
  · rename_i v hget
    obtain rfl := Library.ok_inj hupd
    have hlt' : i.val < n.val := by
      have := (List.getElem?_eq_some_iff.mp hget).1
      simpa [Array.val_to_slice, a.property] using this
    refine ⟨hlt', ?_⟩
    rw [LinkLayerState.arrayMutBack_val a _ (by simp [Slice.from_val, Array.val_to_slice, a.property])]
    simp [Slice.from_val, Array.val_to_slice]

theorem places_array_index_mut_inv {α : Type} {n : Usize} {a : Std.Array α n}
    {s : Slice α} {back : Slice α → Std.Array α n} {idxBack : α → Slice α} {i : Usize} {x : α}
    (hmut : Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (s, back))
    (hidx : Slice.index_mut_usize s i = ok (x, idxBack)) :
    i.val < n.val ∧ a.val[i.val]? = some x ∧
    ∀ y, (back (idxBack y)).val = a.val.set i.val y := by
  rw [LinkLayerState.array_as_mut_eq] at hmut
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  have hlt : i.val < a.to_slice.length := by
    by_contra hge
    have hnone : a.val[i.val]? = none :=
      List.getElem?_eq_none (by simpa [Slice.length, Array.val_to_slice] using hge)
    simp only [Slice.index_mut_usize, Slice.index_usize] at hidx
    simp [hnone] at hidx
  have hspec := Slice.index_mut_usize_spec a.to_slice i hlt
  obtain ⟨⟨x1, bk1⟩, hok1, hx1, hbk1⟩ := Library.ok_of_spec hspec
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hidx.symm.trans hok1)
  have hlt' : i.val < n.val := by simpa [Slice.length, Array.val_to_slice, a.property] using hlt
  refine ⟨hlt', ?_, fun y => ?_⟩
  · have hlen : i.val < a.val.length := by rw [a.property]; exact hlt'
    rw [List.getElem?_eq_getElem hlen]
    simpa [Array.val_to_slice] using congrArg some hx1.symm
  · rw [hbk1, LinkLayerState.arrayMutBack_val a _ (by
      simp [Slice.set, Slice.setAtNat, Array.val_to_slice, a.property])]
    simp [Slice.set, Slice.setAtNat, Array.val_to_slice]

/-- Extra reachable invariants used by the `RouterLink` poll work proofs
beyond the 20-field `PlacesLinkInv` (`nd.reachable_ms > 0` and unique nonzero
`nd.cache` addresses; both are carried by `ExtraSettleInv`). -/
structure PlacesPollWorkExtra (s : PLink) : Prop where
  reachable_pos : 0 < s.nd.reachable_ms.val
  cache_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ ni nj,
    s.nd.cache.val[i]? = some ni → s.nd.cache.val[j]? = some nj →
    ni.address ≠ 0#u128 → ni.address ≠ nj.address

theorem places_advancedLink_inv {s : PLink} {now : U64}
    (hinv : Effect.Interface.PlacesLinkInv s) :
    Effect.Interface.PlacesLinkInv (LinkEffect.advancedLink s now) := by
  unfold LinkEffect.advancedLink
  exact { hinv with device_mtu_min := hinv.device_mtu_min }

theorem places_extra_of_nd_eq {s s' : PLink} (hex : PlacesPollWorkExtra s)
    (hnd : s'.nd = s.nd) : PlacesPollWorkExtra s' :=
  ⟨by rw [hnd]; exact hex.reachable_pos, by rw [hnd]; exact hex.cache_nodup⟩

theorem places_advancedNow_idem (a b : U64) :
    LinkEffect.advancedNow (LinkEffect.advancedNow a b) b = LinkEffect.advancedNow a b := by
  apply UScalar.eq_of_val_eq
  rw [LinkEffect.advancedNow_val, LinkEffect.advancedNow_val]
  omega

/-- Under `cache_nodup`, `nd::Nd::place` locates any nonzero cache slot at its exact index. -/
theorem places_timers_nd_place_spec (s : PLink) (hex : PlacesPollWorkExtra s)
    {place : Usize} {n : nd.Neighbour6} (hplt : place.val < 8)
    (hget : s.nd.cache.val[place.val]? = some n) (hne : n.address ≠ 0#u128) :
    nd.Nd.place Effect.Places.placesMem s.nd n.address = ok place := by
  have hloop : ∀ (k : Nat) (j : Usize), place.val - j.val = k → j.val ≤ place.val →
      nd.Nd.place_loop n.address s.nd.cache.to_slice j = ok place := by
    intro k
    induction k with
    | zero =>
      intro j hk hle
      have hjeq : j = place := UScalar.eq_of_val_eq (by omega)
      subst hjeq
      have hlt : j < Slice.len s.nd.cache.to_slice := by
        have := Slice.len_val s.nd.cache.to_slice
        have : s.nd.cache.to_slice.val.length = 8 := by simp [Array.val_to_slice, s.nd.cache.property]
        scalar_tac
      obtain ⟨en, hen, henv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice j (by
          simp only [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac))
      have heq : en = n := by
        have hlen : j.val < s.nd.cache.val.length := by rw [s.nd.cache.property]; scalar_tac
        rw [List.getElem?_eq_getElem hlen] at hget
        have h1 : en = s.nd.cache.val[j.val] := by simpa [Array.val_to_slice] using henv
        exact h1.trans (Option.some.inj hget)
      rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, hen, Std.bind_ok, heq, ite_eq_left rfl]
    | succ k ih =>
      intro j hk hle
      have hjlt : j.val < place.val := by omega
      have hlt : j < Slice.len s.nd.cache.to_slice := by
        have := Slice.len_val s.nd.cache.to_slice
        have : s.nd.cache.to_slice.val.length = 8 := by simp [Array.val_to_slice, s.nd.cache.property]
        scalar_tac
      obtain ⟨en, hen, henv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice j (by
          simp only [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac))
      have hgetj : s.nd.cache.val[j.val]? = some en := by
        have hlen : j.val < s.nd.cache.val.length := by rw [s.nd.cache.property]; scalar_tac
        rw [List.getElem?_eq_getElem hlen]
        simpa [Array.val_to_slice] using congrArg some henv.symm
      have hdiff : en.address ≠ n.address := fun h =>
        hex.cache_nodup place.val j.val hplt (by omega) (by omega) n en hget hgetj hne h.symm
      obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, hen, Std.bind_ok, ite_eq_right hdiff,
        hnxt, Std.bind_ok]
      exact ih nxt (by scalar_tac) (by scalar_tac)
  unfold nd.Nd.place
  change (do
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
    if n.address = 0#u128 then ok (Slice.len cache)
    else nd.Nd.place_loop n.address cache 0#usize) = ok place
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok, ite_eq_right hne]
  exact hloop place.val 0#usize (by scalar_tac) (by scalar_tac)

/-! ## 2. Potentials, notice supply, and send-own rank counters -/

/-- Whether a neighbour cache row's reachability timer has elapsed at `t`. -/
def slotElapsed (s : PLink) (t : U64) (n : nd.Neighbour6) : Bool :=
  match n.entry.reach with
  | .Incomplete => decide (n.since.val ≤ t.val ∧ s.nd.retrans_ms.val ≤ t.val - n.since.val)
  | .Reachable => decide (n.since.val ≤ t.val ∧ s.nd.reachable_ms.val ≤ t.val - n.since.val)
  | .Stale => false
  | .Delay => decide (n.since.val ≤ t.val ∧ nd.DELAY_FIRST_PROBE_TIME_MS.val ≤ t.val - n.since.val)
  | .Probe => decide (n.since.val ≤ t.val ∧ s.nd.retrans_ms.val ≤ t.val - n.since.val)

/-- Per-slot timer work potential (`∈ {0, 1, 2}`). -/
def slotTimerPot (s : PLink) (t : U64) (n : nd.Neighbour6) : Nat :=
  if n.address = 0#u128 then 0
  else if n.failed then 1
  else match n.want_ns with
    | .Nothing => if slotElapsed s t n then 2 else 0
    | _ => 0

/-- Total timer work potential across the 8 IPv6 neighbour cache slots (`≤ 16`). -/
def cacheTimerPot (s : PLink) (t : U64) : Nat :=
  sumFin (fun j => Option.elim (s.nd.cache.val[j]?) 0 (slotTimerPot s t)) 8

/-- Number of live (nonzero-address) IPv6 neighbour cache slots (`≤ 8`). -/
def cacheNonzero (s : PLink) : Nat :=
  sumFin (fun j => Option.elim (s.nd.cache.val[j]?) 0
    (fun n => if n.address ≠ 0#u128 then 1 else 0)) 8

/-- Amortized timer potential at fixed effective time `t` (`≤ 6120`). -/
def timerPot (s : PLink) (t : U64) : Nat :=
  360 * cacheTimerPot s t + 45 * cacheNonzero s

noncomputable section
open Classical

/-- Tentative IPv6 own-address slots (`≤ 8`). -/
def tentativeOwnCount (s : PLink) : Nat :=
  sumFin (fun j => Option.elim (s.nd.own.val[j]?) 0
    (fun o => if j < s.nd.own_len.val ∧ o.state = .Tentative then 1 else 0)) 8

/-- Live non-failed IPv6 cache slots (`≤ 8`). -/
def unfailedCacheCount (s : PLink) : Nat :=
  sumFin (fun j => Option.elim (s.nd.cache.val[j]?) 0
    (fun n => if n.address ≠ 0#u128 ∧ ¬ n.failed then 1 else 0)) 8

/-- Pending IPv4 ARP neighbour slots (`≤ 8`). -/
def pendingArpCount (s : PLink) : Nat :=
  sumFin (fun j => Option.elim (s.neighbours.val[j]?) 0
    (fun n => if n.kept = .Wanted ∨ n.kept = .Unresolved then 1 else 0)) 8

/-- Total supply of upward notices (queued + yet-to-be-generated; `≤ 56`). -/
def owedSupply (s : PLink) : Nat :=
  s.owed_up_len.val + tentativeOwnCount s + unfailedCacheCount s + pendingArpCount s

/-- Per-slot pending NS emission potential (`∈ {0, 1}`). -/
def slotNsPending (s : PLink) (t : U64) (n : nd.Neighbour6) : Nat :=
  if n.address = 0#u128 then 0
  else match n.want_ns with
    | .Nothing => if ¬ n.failed ∧ slotElapsed s t n then 1 else 0
    | _ => 1

/-- Ready DAD probes at `t` (`≤ 8`). -/
def dadReadyCount (s : PLink) (t : U64) : Nat :=
  sumFin (fun j => Option.elim (s.nd.own.val[j]?) 0
    (fun o => if j < s.nd.own_len.val ∧ o.state = .Tentative ∧
        o.dad.sent.val < s.nd.dad_transmits.val ∧
        (o.dad.sent = 0#u32 ∨ (o.last.val ≤ t.val ∧ s.nd.retrans_ms.val ≤ t.val - o.last.val))
      then 1 else 0)) 8

/-- Pending NS emissions across the 8 IPv6 neighbour cache slots (`≤ 8`). -/
def nsPendingCount (s : PLink) (t : U64) : Nat :=
  sumFin (fun j => Option.elim (s.nd.cache.val[j]?) 0 (slotNsPending s t)) 8

/-- Whether an RS probe is ready at `t` (`≤ 1`). -/
def rsReadyCount (s : PLink) (t : U64) : Nat :=
  if s.nd.solicit_at ≠ core.num.U64.MAX ∧ s.nd.solicitations < nd.MAX_RTR_SOLICITATIONS ∧
      (if s.nd.solicitations = 0#u8 then
        s.nd.enabled_at.val ≤ t.val ∧ s.nd.rs_delay.val ≤ t.val - s.nd.enabled_at.val
      else match s.nd.last_rs with
        | .Never => true
        | .At a => a.val ≤ t.val ∧ nd.RTR_SOLICITATION_INTERVAL_MS.val ≤ t.val - a.val)
  then 1 else 0

/-- Wanted ARP requests at `t` (`≤ 8`). -/
def arpWantedCount (s : PLink) (t : U64) : Nat :=
  if s.addresses_len = 0#usize then 0
  else sumFin (fun j => Option.elim (s.neighbours.val[j]?) 0
    (fun n => if (n.kept = .Wanted ∨ n.kept = .Unresolved) ∧ n.want = .Yes ∧
        n.sent < ARP_ATTEMPTS ∧
        (match n.asked with
          | .Never => true
          | .At a => a.val ≤ t.val ∧ RETRY_MS.val ≤ t.val - a.val)
      then 1 else 0)) 8

end

private theorem ite_one_zero_le {p : Prop} {inst : Decidable p} : (@ite _ p inst 1 0) ≤ 1 := by
  cases inst with | isFalse _ => exact Nat.zero_le _ | isTrue _ => exact Nat.le_refl _

theorem timerPot_le (s : PLink) (t : U64) : timerPot s t ≤ 6120 := by
  have h1 : cacheTimerPot s t ≤ 8 * 2 := sumFin_le_const 8 fun j _ => by
    cases s.nd.cache.val[j]? with
    | none => exact Nat.zero_le _
    | some n =>
      dsimp only [Option.elim]; unfold slotTimerPot
      split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))
  have h2 : cacheNonzero s ≤ 8 * 1 := sumFin_le_const 8 fun j _ => by
    cases s.nd.cache.val[j]? with | none => exact Nat.zero_le _ | some _ => dsimp only [Option.elim]; exact ite_one_zero_le
  unfold timerPot; omega

theorem owedSupply_le (s : PLink) (hinv : Effect.Interface.PlacesLinkInv s) :
    owedSupply s ≤ 56 := by
  have h1 : tentativeOwnCount s ≤ 8 * 1 := sumFin_le_const 8 fun j _ => by
    cases s.nd.own.val[j]? with | none => exact Nat.zero_le _ | some _ => dsimp only [Option.elim]; exact ite_one_zero_le
  have h2 : unfailedCacheCount s ≤ 8 * 1 := sumFin_le_const 8 fun j _ => by
    cases s.nd.cache.val[j]? with | none => exact Nat.zero_le _ | some _ => dsimp only [Option.elim]; exact ite_one_zero_le
  have h3 : pendingArpCount s ≤ 8 * 1 := sumFin_le_const 8 fun j _ => by
    cases s.neighbours.val[j]? with | none => exact Nat.zero_le _ | some _ => dsimp only [Option.elim]; exact ite_one_zero_le
  have h4 := hinv.owed_up_len_le
  unfold owedSupply; omega

theorem sendOwn_counts_le (s : PLink) (t : U64) :
    dadReadyCount s t ≤ 8 ∧ nsPendingCount s t ≤ 8 ∧ rsReadyCount s t ≤ 1 ∧ arpWantedCount s t ≤ 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (sumFin_le_const (c := 1) 8 fun j _ => by
      cases s.nd.own.val[j]? with | none => exact Nat.zero_le _ | some _ => dsimp only [Option.elim]; exact ite_one_zero_le).trans (by omega)
  · exact (sumFin_le_const (c := 1) 8 fun j _ => by
      cases s.nd.cache.val[j]? with
      | none => exact Nat.zero_le _
      | some n =>
        dsimp only [Option.elim]; unfold slotNsPending
        split <;> first | omega | (split <;> first | omega | (split <;> omega))).trans (by omega)
  · unfold rsReadyCount; exact ite_one_zero_le
  · unfold arpWantedCount; split
    · exact Nat.zero_le _
    · exact (sumFin_le_const (c := 1) 8 fun j _ => by
        cases s.neighbours.val[j]? with | none => exact Nat.zero_le _ | some _ => dsimp only [Option.elim]; exact ite_one_zero_le).trans (by omega)

/-- Monotonicity of clock, timer intervals, and send-own frame counters at fixed `t`. -/
structure SendOwnMono (t : U64) (s s' : PLink) : Prop where
  now_eq : s'.now = s.now
  retrans_eq : s'.nd.retrans_ms = s.nd.retrans_ms
  reachable_eq : s'.nd.reachable_ms = s.nd.reachable_ms
  owed_le : s'.owed_len.val ≤ s.owed_len.val
  dad_le : dadReadyCount s' t ≤ dadReadyCount s t
  ns_le : nsPendingCount s' t ≤ nsPendingCount s t
  rs_le : rsReadyCount s' t ≤ rsReadyCount s t
  arp_le : arpWantedCount s' t ≤ arpWantedCount s t

theorem SendOwnMono.refl (t : U64) (s : PLink) : SendOwnMono t s s :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem SendOwnMono.trans {t : U64} {a b c : PLink}
    (h1 : SendOwnMono t a b) (h2 : SendOwnMono t b c) : SendOwnMono t a c :=
  ⟨h2.now_eq.trans h1.now_eq, h2.retrans_eq.trans h1.retrans_eq,
   h2.reachable_eq.trans h1.reachable_eq, Nat.le_trans h2.owed_le h1.owed_le,
   Nat.le_trans h2.dad_le h1.dad_le, Nat.le_trans h2.ns_le h1.ns_le,
   Nat.le_trans h2.rs_le h1.rs_le, Nat.le_trans h2.arp_le h1.arp_le⟩

theorem elapsed_iff (now since dur : U64) (b : Bool) :
    elapsed now since dur = ok b ↔
      b = decide (since.val ≤ now.val ∧ dur.val ≤ now.val - since.val) := by
  rw [LinkLayerState.elapsed_spec, ok.injEq]
  have hd : decide (since.val + dur.val ≤ now.val) =
      decide (since.val ≤ now.val ∧ dur.val ≤ now.val - since.val) := by
    by_cases h1 : since.val + dur.val ≤ now.val
    · have h2 : since.val ≤ now.val ∧ dur.val ≤ now.val - since.val := by omega
      simp [h1, h2]
    · have h2 : ¬ (since.val ≤ now.val ∧ dur.val ≤ now.val - since.val) := by omega
      simp [h1, h2]
  rw [hd]; exact eq_comm

/-! ## 3. Leaf maintenance step lemmas -/

theorem places_pop_owed_step {s s' : PLink} {offset : Usize} {item : Owed}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (h : Link.pop_owed Effect.Places.placesMem s offset = ok (item, s')) :
    Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val + 1 = s.owed_len.val ∧
    s'.now = s.now ∧ s'.nd = s.nd ∧ s'.neighbours = s.neighbours ∧
    s'.addresses_len = s.addresses_len ∧ s'.owed_up_len = s.owed_up_len := by
  cases (LinkEffect.pop_owed_effect Effect.Places.placesMem s offset item s').mp h with
  | @first _ _ start _ _ read _ _ next count =>
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok _ at read
    rw [LinkLayerState.array_as_ref_eq] at read
    obtain rfl := Library.ok_inj read
    have hlen8 : Slice.len s.owed.to_slice = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
    rw [hlen8] at next
    have hstart : start.val < 8 := by
      unfold after at next
      obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
      split at next <;> (obtain rfl := Library.ok_inj next; scalar_tac)
    exact ⟨{ hinv with owed_start_lt := hstart,
                       owed_len_le := (by dsimp only; have := hinv.owed_len_le; omega) },
      count, rfl, rfl, rfl, rfl, rfl⟩
  | later _ _ _ _ _ _ count =>
    exact ⟨{ hinv with owed_len_le := (by dsimp only; have := hinv.owed_len_le; omega) },
      count, rfl, rfl, rfl, rfl, rfl⟩

/-- Replace the owed ring fields on a `PlacesLink`. -/
abbrev owedLoopLink (l : Effect.Interface.PlacesLink) (owed : Std.Array Owed 8#usize)
    (owed_start owed_len : Usize) : Effect.Interface.PlacesLink :=
  { l with owed := owed, owed_start := owed_start, owed_len := owed_len }

/-- Unpacked 28-tuple of fields returned by owed-ring loops. -/
abbrev linkTuple (l : Effect.Interface.PlacesLink) :=
  (l.medium, l.receive_limit, l.device_mtu, l.address,
    l.addresses, l.addresses_len, l.ipv4_broadcasts, l.broadcasts_capacity,
    l.broadcasts_len, l.neighbours, l.neighbours_used, l.neighbour_hint,
    l.keep_ms, l.unreachable_ms, l.nd, l.owed, l.owed_start, l.owed_len,
    l.owed_up, l.owed_up_start, l.owed_up_len, l.upward_notices, l.now,
    l.due, l.arp_due, l.deferred, l.last_deferral, l.prior_deferral)

private abbrev owedLoopFrom (l : PLink)
    (tup : Medium × Usize × U32 × Array U8 6#usize × Array U32 4#usize × Usize ×
      Array U32 4#usize × Usize × Usize × Array Neighbour 8#usize × Usize × NeighbourHint ×
      U64 × U64 × nd.Nd memory.RouterLink (Array U32 4#usize) (Array Neighbour 8#usize)
      (Array nd.Own 8#usize) (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize)
      (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize) ×
      Array Owed 8#usize × Usize × Usize × Array OwedUp 32#usize × Usize × Usize × Usize ×
      U64 × U64 × U64 × When × When × When) : PLink :=
  owedLoopLink l tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem places_drop_owed_na_to_step {s s' : PLink} {dst : U128} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to
      Effect.Places.placesMem s dst).run = ok (s', c)) :
    c ≤ 270 ∧ Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val ∧
    s'.now = s.now ∧ s'.nd = s.nd ∧ s'.neighbours = s.neighbours ∧
    s'.addresses_len = s.addresses_len ∧ s'.owed_up_len = s.owed_up_len := by
  have hbd : c ≤ 270 := by
    have hb : Bounded (fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to
        Effect.Places.placesMem s dst) 270 := by
      unfold fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_storage_sub (fun rows _ => ?_) (by omega)
      refine Bounded.bind_sub
        ((fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to_loop_rounds_le
          Effect.Places.placesMem s dst (Slice.len rows) 0#usize hinv.owed_len_le).mono (K' := 264) (by
            have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero]
            have := Nat.mul_le_mul_right (9 + 3 * 8) hinv.owed_len_le; omega))
        (fun row _ _ => ?_) (by omega)
      rcases row with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      exact Bounded.pure_le _ _
    exact hb.run_le hrun
  have hnat := (fictionet_layer_link.Counted.discovery.Link.drop_owed_na_to.erase
    Effect.Places.placesMem s dst s').mpr ⟨c, hrun⟩
  have hloop : ∀ (size : Usize) (l : PLink) (k : Usize),
      _root_.Counted.OkThen (discovery.Link.drop_owed_na_to_loop Effect.Places.placesMem l dst size k)
        (fun tup => Effect.Interface.PlacesLinkInv l →
          let l' := owedLoopFrom l tup
          tup = linkTuple l' ∧ Effect.Interface.PlacesLinkInv l' ∧ l'.owed_len.val ≤ l.owed_len.val) := by
    intro size
    apply discovery.Link.drop_owed_na_to_loop.fixpoint_induct
      (motive := fun f => ∀ l k, _root_.Counted.OkThen (f l k) fun tup =>
        Effect.Interface.PlacesLinkInv l →
          let l' := owedLoopFrom l tup
          tup = linkTuple l' ∧ Effect.Interface.PlacesLinkInv l' ∧ l'.owed_len.val ≤ l.owed_len.val)
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply _root_.Counted.okThen_func_admissible
    · intro _ ih l k
      rw [_root_.Counted.okThen_iff]; intro tup hr hl; dsimp only at hr
      split at hr
      · obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        split at hr
        · obtain ⟨⟨item, l1⟩, hpop, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
          obtain ⟨hl1, hdec, _, _, _, _, _⟩ := places_pop_owed_step hl hpop
          obtain ⟨htup, hl', hle'⟩ := (_root_.Counted.okThen_iff _ _).mp (ih l1 k) tup hr hl1
          have hl'eq : owedLoopFrom l1 tup = owedLoopFrom l tup := by
            cases (LinkEffect.pop_owed_effect Effect.Places.placesMem l k item l1).mp hpop <;> rfl
          rw [hl'eq] at htup hl' hle'; exact ⟨htup, hl', by omega⟩
        · obtain ⟨k1, _, hr⟩ := Library.bind_ok_inv hr
          exact (_root_.Counted.okThen_iff _ _).mp (ih l k1) tup hr hl
      · obtain rfl := Library.ok_inj hr; exact ⟨rfl, hl, Nat.le_refl _⟩
  unfold discovery.Link.drop_owed_na_to at hnat
  obtain ⟨rows, _, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨tup, ht, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨htup, hl', hle'⟩ := (_root_.Counted.okThen_iff _ _).mp (hloop (Slice.len rows) s 0#usize) tup ht hinv
  rw [htup] at hnat; obtain rfl := Library.ok_inj hnat
  exact ⟨hbd, hl', hle', rfl, rfl, rfl, rfl, rfl⟩

theorem places_resolve_owed_na_step {s s' : PLink} {now : U64} {dst : U128} {en : nd.Entry}
    {c : Nat} (hinv : Effect.Interface.PlacesLinkInv s)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.resolve_owed_na
      Effect.Places.placesMem s now dst en).run = ok (s', c)) :
    c ≤ 295 ∧ Effect.Interface.PlacesLinkInv s' ∧ s'.owed_len.val ≤ s.owed_len.val ∧
    s'.now = s.now ∧ s'.nd = s.nd ∧ s'.neighbours = s.neighbours ∧
    s'.addresses_len = s.addresses_len ∧ s'.owed_up_len = s.owed_up_len := by
  have hbd : c ≤ 295 := by
    have hb : Bounded (fictionet_layer_link.Counted.discovery.Link.resolve_owed_na
        Effect.Places.placesMem s now dst en) 295 := by
      unfold fictionet_layer_link.Counted.discovery.Link.resolve_owed_na
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (by cases en.reach <;> exact Bounded.pure_le _ 0)
        (fun b _ _ => ?_) (by omega)
      bound_ite
      · exact Bounded.pure_le _ _
      · refine Bounded.bind_storage_sub (fun rows _ => ?_) (by omega)
        refine Bounded.bind_sub
          ((fictionet_layer_link.Counted.discovery.Link.resolve_owed_na_loop_rounds_le
            Effect.Places.placesMem s now dst en.link (Slice.len rows) 0#usize hinv.owed_len_le).mono (K' := 288) (by
              have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero]
              have := Nat.mul_le_mul_right (12 + 3 * 8) hinv.owed_len_le; omega))
          (fun row _ _ => ?_) (by omega)
        rcases row with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
        exact Bounded.pure_le _ _
    exact hb.run_le hrun
  have hnat := (fictionet_layer_link.Counted.discovery.Link.resolve_owed_na.erase
    Effect.Places.placesMem s now dst en s').mpr ⟨c, hrun⟩
  have hloop : ∀ (size : Usize) (l : PLink) (k : Usize),
      _root_.Counted.OkThen (discovery.Link.resolve_owed_na_loop Effect.Places.placesMem l now dst en.link size k)
        (fun tup => Effect.Interface.PlacesLinkInv l →
          let l' := owedLoopFrom l tup
          tup = linkTuple l' ∧ Effect.Interface.PlacesLinkInv l' ∧ l'.owed_len.val ≤ l.owed_len.val) := by
    intro size
    apply discovery.Link.resolve_owed_na_loop.fixpoint_induct
      (motive := fun f => ∀ l k, _root_.Counted.OkThen (f l k) fun tup =>
        Effect.Interface.PlacesLinkInv l →
          let l' := owedLoopFrom l tup
          tup = linkTuple l' ∧ Effect.Interface.PlacesLinkInv l' ∧ l'.owed_len.val ≤ l.owed_len.val)
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply _root_.Counted.okThen_func_admissible
    · intro _ ih l k
      rw [_root_.Counted.okThen_iff]; intro tup hr hl; dsimp only at hr
      split at hr
      · obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨item, _, hr⟩ := Library.bind_ok_inv hr
        cases item with
        | Arp _ =>
          obtain ⟨k1, _, hr⟩ := Library.bind_ok_inv hr
          exact (_root_.Counted.okThen_iff _ _).mp (ih l k1) tup hr hl
        | Nd out =>
          dsimp only at hr
          by_cases hdst : out.destination = dst
          · rw [ite_eq_left hdst] at hr
            obtain ⟨⟨_, exp⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
            cases exp with
            | true =>
              simp only [↓reduceIte] at hr
              obtain ⟨⟨it, l1⟩, hpop, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
              obtain ⟨hl1, hdec, _, _, _, _, _⟩ := places_pop_owed_step hl hpop
              obtain ⟨htup, hl', hle'⟩ := (_root_.Counted.okThen_iff _ _).mp (ih l1 k) tup hr hl1
              have hl'eq : owedLoopFrom l1 tup = owedLoopFrom l tup := by
                cases (LinkEffect.pop_owed_effect Effect.Places.placesMem l k it l1).mp hpop <;> rfl
              rw [hl'eq] at htup hl' hle'; exact ⟨htup, hl', by omega⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hr
              obtain ⟨⟨_, bk⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
              obtain ⟨s2, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨k1, _, hr⟩ := Library.bind_ok_inv hr
              have hlow : Effect.Interface.PlacesLinkInv { l with owed := bk s2 } :=
                { hl with device_mtu_min := hl.device_mtu_min }
              exact (_root_.Counted.okThen_iff _ _).mp (ih { l with owed := bk s2 } k1) tup hr hlow
          · rw [ite_eq_right hdst] at hr
            obtain ⟨k1, _, hr⟩ := Library.bind_ok_inv hr
            exact (_root_.Counted.okThen_iff _ _).mp (ih l k1) tup hr hl
      · obtain rfl := Library.ok_inj hr; exact ⟨rfl, hl, Nat.le_refl _⟩
  unfold discovery.Link.resolve_owed_na at hnat
  obtain ⟨b, _, hnat⟩ := Library.bind_ok_inv hnat
  split at hnat
  · obtain rfl := Library.ok_inj hnat
    exact ⟨hbd, hinv, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rows, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨tup, ht, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨htup, hl', hle'⟩ := (_root_.Counted.okThen_iff _ _).mp (hloop (Slice.len rows) s 0#usize) tup ht hinv
    rw [htup] at hnat; obtain rfl := Library.ok_inj hnat
    exact ⟨hbd, hl', hle', rfl, rfl, rfl, rfl, rfl⟩

private theorem queue_up_step {s s' : PLink} {item : OwedUp} {lim : Usize} {b : Bool}
    (h : Link.queue_up Effect.Places.placesMem s item lim = ok (b, s')) :
    s'.owed_up_len.val ≤ s.owed_up_len.val + 1 ∧ s'.nd = s.nd ∧ s'.neighbours = s.neighbours ∧
    s'.owed_len = s.owed_len ∧ s'.now = s.now ∧ s'.addresses_len = s.addresses_len := by
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s item lim b s').mp h with
  | full => exact ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩
  | queued _ _ _ _ _ hc => exact ⟨by dsimp only; omega, rfl, rfl, rfl, rfl, rfl⟩

open Classical in
theorem places_dad_timer_step {s s' : PLink} {now : U64} {at_ : Usize} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hat : at_.val < s.nd.own_len.val)
    (htent : ∃ o, s.nd.own.val[at_.val]? = some o ∧ o.state = .Tentative)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.dad_timer
      Effect.Places.placesMem s now at_).run = ok (s', c)) :
    c ≤ 18 ∧ Effect.Interface.PlacesLinkInv s' ∧ PlacesPollWorkExtra s' ∧
    owedSupply s' ≤ owedSupply s ∧ timerPot s' now = timerPot s now ∧ SendOwnMono now s s' := by
  have hbd : c ≤ 18 := by
    have hc : 1 + 1 + fictionet_layer_link.Counted.nd.dad_done.cost + 1 + 1 + 6 ≤ 18 := by
      cost_norm; omega
    have hb : Bounded (fictionet_layer_link.Counted.discovery.Link.dad_timer
        Effect.Places.placesMem s now at_) 18 := by
      have howe := Work.Interface.places_owe_up_work
      refine Bounded.mono ?_ hc
      unfold fictionet_layer_link.Counted.discovery.Link.dad_timer
      bound_done_split
    exact hb.run_le hrun
  have hnat := (fictionet_layer_link.Counted.discovery.Link.dad_timer.erase
    Effect.Places.placesMem s now at_ s').mpr ⟨c, hrun⟩
  unfold discovery.Link.dad_timer at hnat
  obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨own, _, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨b, _, hnat⟩ := Library.bind_ok_inv hnat
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hnat
    obtain rfl := Library.ok_inj hnat
    exact ⟨hbd, hinv, hex, Nat.le_refl _, rfl, SendOwnMono.refl now s⟩
  | true =>
    simp only [↓reduceIte] at hnat
    obtain ⟨⟨s1, ab1⟩, hm1, hnat⟩ := Library.bind_ok_inv hnat; simp only [Std.uncurry_apply_pair] at hnat
    obtain ⟨⟨o1, ib1⟩, hi1, hnat⟩ := Library.bind_ok_inv hnat; simp only [Std.uncurry_apply_pair] at hnat
    obtain ⟨⟨s3, ab2⟩, hm2, hnat⟩ := Library.bind_ok_inv hnat; simp only [Std.uncurry_apply_pair] at hnat
    obtain ⟨⟨o2, ib2⟩, hi2, hnat⟩ := Library.bind_ok_inv hnat; simp only [Std.uncurry_apply_pair] at hnat
    obtain ⟨gen1, _, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨⟨qb, s1'⟩, howe, hnat⟩ := Library.bind_ok_inv hnat; simp only [Std.uncurry_apply_pair] at hnat
    obtain rfl := Library.ok_inj hnat
    obtain ⟨hlt1, _, hset1⟩ := places_array_index_mut_inv hm1 hi1
    obtain ⟨_, hget2, hset2⟩ := places_array_index_mut_inv hm2 hi2
    have hat8 : at_.val < 8 := by have := hinv.own_len_le; omega
    have ht1 : (ab1 (ib1 { o1 with state := nd.OwnState.Assigned })).val =
        s.nd.own.val.set at_.val { o1 with state := nd.OwnState.Assigned } := hset1 _
    have ht2 : (ab2 (ib2 { o2 with deadline := core.num.U64.MAX })).val =
        (s.nd.own.val.set at_.val { o1 with state := nd.OwnState.Assigned }).set at_.val
          { o2 with deadline := core.num.U64.MAX } := by rw [hset2, ht1]
    have ho2 : o2 = { o1 with state := nd.OwnState.Assigned } := by
      rw [ht1, List.getElem?_set_self (by rw [s.nd.own.property]; exact hlt1)] at hget2
      exact Option.some.inj hget2.symm
    have hown_get : ∀ j < 8, (ab2 (ib2 { o2 with deadline := core.num.U64.MAX })).val[j]? =
        if j = at_.val then some { o1 with state := nd.OwnState.Assigned, deadline := core.num.U64.MAX }
        else s.nd.own.val[j]? := by
      intro j hj; rw [ht2, ho2]
      by_cases hjeq : j = at_.val
      · subst hjeq; rw [List.getElem?_set_self (by rw [List.length_set, s.nd.own.property]; exact hlt1)]; simp
      · rw [List.getElem?_set_ne (Ne.symm hjeq), List.getElem?_set_ne (Ne.symm hjeq)]; simp [hjeq]
    let mid : PLink :=
      { s with
        nd := { s.nd with own := ab2 (ib2 { o2 with deadline := core.num.U64.MAX }), generation := gen1 },
        due := 0#u64 }
    have hmidInv : Effect.Interface.PlacesLinkInv mid := { hinv with device_mtu_min := hinv.device_mtu_min }
    have hinv' := Effect.Interface.places_owe_up_inv hmidInv howe
    have hqRun := (LinkEffect.owe_up_run Effect.Places.placesMem).mp howe
    obtain ⟨hup, hnd', hnb', how', hnow', had'⟩ := queue_up_step hqRun
    dsimp only [mid] at hup hnb' how' hnow' had'
    obtain ⟨o0, ho0, hst0⟩ := htent
    have htentDrop : tentativeOwnCount s1' + 1 = tentativeOwnCount s := by
      unfold tentativeOwnCount; rw [hnd']
      have hupd := sumFin_update_eq
        (fun j => Option.elim (s.nd.own.val[j]?) 0 (fun o => if j < s.nd.own_len.val ∧ o.state = .Tentative then 1 else 0))
        (fun j => Option.elim (mid.nd.own.val[j]?) 0 (fun o => if j < mid.nd.own_len.val ∧ o.state = .Tentative then 1 else 0))
        at_.val 8 hat8 (fun j hj hne => by dsimp only [mid]; rw [hown_get j hj, ite_eq_right hne])
      have hl0 : Option.elim (s.nd.own.val[at_.val]?) 0
          (fun o => if at_.val < s.nd.own_len.val ∧ o.state = .Tentative then 1 else 0) = 1 := by
        rw [ho0]; simp [hat, hst0]
      have hl1 : Option.elim (mid.nd.own.val[at_.val]?) 0
          (fun o => if at_.val < mid.nd.own_len.val ∧ o.state = .Tentative then 1 else 0) = 0 := by
        dsimp only [mid]; rw [hown_get at_.val hat8, ite_eq_left rfl]; simp
      rw [hl0, hl1] at hupd; exact hupd
    have hdadLe : dadReadyCount s1' now ≤ dadReadyCount s now := by
      unfold dadReadyCount; rw [hnd']
      refine sumFin_mono 8 fun j hj => ?_
      dsimp only [mid]; rw [hown_get j hj]
      by_cases hjeq : j = at_.val <;> simp [hjeq]
    have hsup : owedSupply s1' ≤ owedSupply s := by
      unfold owedSupply unfailedCacheCount pendingArpCount; rw [hnd', hnb']; dsimp only [mid]; omega
    have htp : timerPot s1' now = timerPot s now := by
      unfold timerPot cacheTimerPot cacheNonzero slotTimerPot slotElapsed; rw [hnd']
    have hmono : SendOwnMono now s s1' :=
      ⟨hnow', by rw [hnd'], by rw [hnd'], by rw [how'], hdadLe,
       by unfold nsPendingCount slotNsPending slotElapsed; rw [hnd'],
       by unfold rsReadyCount; rw [hnd'], by unfold arpWantedCount; rw [had', hnb']⟩
    have hex' : PlacesPollWorkExtra s1' :=
      ⟨by rw [hnd']; exact hex.reachable_pos, by rw [hnd']; exact hex.cache_nodup⟩
    exact ⟨hbd, hinv', hex', hsup, htp, hmono⟩

theorem places_forget6_step {s s' : PLink} {t : U64} {at_ : Usize} {n : nd.Neighbour6}
    {c : Nat} (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hat : at_.val < 8) (hget : s.nd.cache.val[at_.val]? = some n)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.forget6
      Effect.Places.placesMem s at_).run = ok (s', c)) :
    c ≤ 40 ∧ Effect.Interface.PlacesLinkInv s' ∧ PlacesPollWorkExtra s' ∧
    s'.owed_up_len = s.owed_up_len ∧ s'.owed_len = s.owed_len ∧
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    tentativeOwnCount s' = tentativeOwnCount s ∧ pendingArpCount s' = pendingArpCount s ∧
    unfailedCacheCount s' + (if n.address ≠ 0#u128 ∧ ¬ n.failed then 1 else 0) = unfailedCacheCount s ∧
    cacheTimerPot s' t + slotTimerPot s t n = cacheTimerPot s t ∧
    cacheNonzero s' + (if n.address ≠ 0#u128 then 1 else 0) = cacheNonzero s ∧
    (∀ m, s'.nd.cache.val[at_.val]? = some m → m.want_ns = .Nothing) ∧
    SendOwnMono t s s' := by
  have hbd : c ≤ 40 := by
    have hnw : fictionet_layer_link.Counted.noteWork ≤ 35 := by
      unfold fictionet_layer_link.Counted.noteWork; cost_norm; omega
    have hb : Bounded (fictionet_layer_link.Counted.discovery.Link.forget6
        Effect.Places.placesMem s at_) 40 := by
      have hn := fictionet_layer_link.Counted.discovery.Link.note_ns_evicted_work Effect.Places.placesMem
      unfold fictionet_layer_link.Counted.discovery.Link.forget6
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro x _
      refine Bounded.bind_sub ((hn s x).mono hnw) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
      apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _
    exact hb.run_le hrun
  have hnat := (fictionet_layer_link.Counted.discovery.Link.forget6.erase
    Effect.Places.placesMem s at_ s').mpr ⟨c, hrun⟩
  unfold discovery.Link.forget6 at hnat
  obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat; obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨self1, hnote, hnat⟩ := Library.bind_ok_inv hnat
  unfold discovery.Link.note_ns_evicted at hnote
  obtain ⟨u, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
  obtain ⟨⟨s1, ab⟩, hmut, hnat⟩ := Library.bind_ok_inv hnat; simp only [Std.uncurry_apply_pair] at hnat
  obtain ⟨s2, hupd, hnat⟩ := Library.bind_ok_inv hnat; obtain rfl := Library.ok_inj hnat
  dsimp only at hmut; obtain ⟨hlt, hval⟩ := places_array_update_inv hmut hupd
  have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
  have hnow : nd.NO_NEIGHBOUR6.want_ns = .Nothing := by simp [LinkEffect.no_neighbour6_eq]
  have hcg : ∀ j < 8, (ab s2).val[j]? =
      if j = at_.val then some nd.NO_NEIGHBOUR6 else s.nd.cache.val[j]? := by
    intro j hj
    rw [hval]
    by_cases hjeq : j = at_.val
    · subst hjeq; rw [List.getElem?_set_self (by rw [s.nd.cache.property]; exact hlt)]; simp
    · rw [List.getElem?_set_ne (Ne.symm hjeq)]; simp [hjeq]
  have hinv' : Effect.Interface.PlacesLinkInv
      { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } :=
    { hinv with device_mtu_min := hinv.device_mtu_min }
  have hex' : PlacesPollWorkExtra
      { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } :=
    { reachable_pos := hex.reachable_pos
      cache_nodup := by
        intro i j hi hj hne a b ha hb ha0
        rw [hcg i hi] at ha; rw [hcg j hj] at hb
        by_cases hi' : i = at_.val
        · simp [hi'] at ha; subst ha; exact absurd hno0 ha0
        · simp [hi'] at ha
          by_cases hj' : j = at_.val
          · simp [hj'] at hb; subst hb; rw [hno0]; exact ha0
          · simp [hj'] at hb; exact hex.cache_nodup i j hi hj hne a b ha hb ha0 }
  have huf : unfailedCacheCount { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } +
      (if n.address ≠ 0#u128 ∧ ¬ n.failed then 1 else 0) = unfailedCacheCount s := by
    unfold unfailedCacheCount
    have h := sumFin_update_eq
      (fun j => Option.elim (s.nd.cache.val[j]?) 0 (fun x => if x.address ≠ 0#u128 ∧ ¬ x.failed then 1 else 0))
      (fun j => Option.elim ((ab s2).val[j]?) 0 (fun x => if x.address ≠ 0#u128 ∧ ¬ x.failed then 1 else 0))
      at_.val 8 hat (fun j hj hne => by rw [hcg j hj, ite_eq_right hne])
    rw [hget, hcg at_.val hat, ite_eq_left rfl] at h
    simpa [hno0] using h
  have htp : cacheTimerPot { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } t +
      slotTimerPot s t n = cacheTimerPot s t := by
    unfold cacheTimerPot
    have hpot : slotTimerPot { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } t =
        slotTimerPot s t := by funext x; unfold slotTimerPot slotElapsed; rfl
    rw [hpot]
    have h := sumFin_update_eq
      (fun j => Option.elim (s.nd.cache.val[j]?) 0 (slotTimerPot s t))
      (fun j => Option.elim ((ab s2).val[j]?) 0 (slotTimerPot s t))
      at_.val 8 hat (fun j hj hne => by rw [hcg j hj, ite_eq_right hne])
    rw [hget, hcg at_.val hat, ite_eq_left rfl] at h
    have hz : slotTimerPot s t nd.NO_NEIGHBOUR6 = 0 := by unfold slotTimerPot; simp [hno0]
    simpa [hz] using h
  have hnz : cacheNonzero { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } +
      (if n.address ≠ 0#u128 then 1 else 0) = cacheNonzero s := by
    unfold cacheNonzero
    have h := sumFin_update_eq
      (fun j => Option.elim (s.nd.cache.val[j]?) 0 (fun x => if x.address ≠ 0#u128 then 1 else 0))
      (fun j => Option.elim ((ab s2).val[j]?) 0 (fun x => if x.address ≠ 0#u128 then 1 else 0))
      at_.val 8 hat (fun j hj hne => by rw [hcg j hj, ite_eq_right hne])
    rw [hget, hcg at_.val hat, ite_eq_left rfl] at h
    simpa [hno0] using h
  have hns : nsPendingCount { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } t ≤
      nsPendingCount s t := by
    unfold nsPendingCount
    refine sumFin_mono 8 fun j hj => ?_
    rw [hcg j hj]
    by_cases hjeq : j = at_.val
    · simp only [hjeq, ↓reduceIte, Option.elim_some]
      have hz : slotNsPending { s with nd := { s.nd with ns_unheld := u, cache := ab s2 } } t
          nd.NO_NEIGHBOUR6 = 0 := by unfold slotNsPending; simp [hno0]
      rw [hz]; exact Nat.zero_le _
    · rw [ite_eq_right hjeq]; exact Nat.le_refl _
  have hmwn : ∀ m, (ab s2).val[at_.val]? = some m → m.want_ns = .Nothing := by
    intro m hm; rw [hcg at_.val hat, ite_eq_left rfl] at hm
    obtain rfl := Option.some.inj hm.symm; exact hnow
  exact ⟨hbd, hinv', hex', rfl, rfl, rfl, rfl, rfl, rfl, rfl, huf, htp, hnz, hmwn,
    ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hns, Nat.le_refl _, Nat.le_refl _⟩⟩

end RouterProofs.Top
