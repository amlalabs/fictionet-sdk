import TcpLayer.Lemmas.NoHangs.Prepare.Host.Offer
import TcpLayer.Lemmas.NoHangs.RowSums
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # Clearing old deferral marks keeps `nhSilent`

`clear_deferred_silent_eq`: `choose_len` clears the deferral marks when they
were set at another time than the one it runs at (`maybe_clear_deferred`).
Such marks were not counted (`marksAt`), and after the clear none are
(`deferred_at := FAR`); a cleared row owes again, and its deferral bit was 1
already. So `nhSilent` stays. The cleared rows stay `RowPre`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopTimersDeferred (walkRow walkRow_eq cleared clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- With no mark in force, the walk's clear leaves a row's `rowSilent`. -/
theorem rowSilent_walkRow {Bf Rn : Type} (e : Nat) (b : Bool) (row : conn.Conn Bf Rn) :
    rowSilent e false (walkRow b row) = rowSilent e false row := by
  obtain ⟨o, c, heq⟩ := walkRow_eq b row
  rw [heq]
  unfold rowSilent coldAt
  simp only [Bool.false_and, or_true, ↓reduceIte]
  rfl

theorem rowPre_walkRow
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst} {clk : U64} (b : Bool) {row : conn.Conn Bf Rn}
    (h : RowPre lwE clk row) : RowPre lwE clk (walkRow b row) := by
  refine ⟨TcpLayerTopTimersQuiet.walkRow_preserves_quiet_wf mem clk b row h.1, ?_⟩
  obtain ⟨o, c, heq⟩ := walkRow_eq b row
  rw [heq]
  exact h.2.of_same rfl rfl rfl (Or.inr rfl)

/-- The head's bit reads the ring's length and whether the head is marked. -/
theorem headBit_congr_iff {e : Nat} {s t : Tcp M Bf Rn Rw Ow} (ho : t.owed_len = s.owed_len)
    (hd : owedDeferredAt e t ↔ owedDeferredAt e s) : headBit e t = headBit e s := by
  have hp : owedDeferredAt e t = owedDeferredAt e s := propext hd
  unfold headBit
  rw [ho, hp]

/-- `effAt` is below `FAR` while the clock is. -/
theorem effAt_lt_far (now : U64) (s : Tcp M Bf Rn Rw Ow) (hfar : s.clock.val < seq.FAR.val) :
    effAt now s < seq.FAR.val := by
  unfold effAt
  split <;> omega

/-- **Clearing marks set at another time keeps `nhSilent`.** -/
theorem clear_deferred_silent_eq
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (now : U64) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hfar : s.clock.val < seq.FAR.val)
    (hne : s.deferred_at.val ≠ effAt now s)
    (hwf : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      RowPre (runsLaw laws) s.clock row)
    {s' : Tcp M Bf Rn Rw Ow} (h : Tcp.clear_deferred mem s = ok s') :
    nhSilent mem now s' = nhSilent mem now s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n ∧
      s'.clock = s.clock ∧ s'.owed_len = s.owed_len ∧
      (∀ i row, i.val < n.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some row) →
        RowPre (runsLaw laws) s'.clock row) := by
  obtain ⟨t', ht', hc', hrows'⟩ := clear_deferred_spec mem laws.rows s (fun _ => ⟨n, hcnt⟩)
  rw [ht'] at h; obtain rfl := ok_inj h
  set b := (s.deferred_mask &&& DEFERRED_ROWS) != 0#u8
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = ok n := hc'.trans hcnt
  have heff : effAt now (cleared s t') = effAt now s := rfl
  have hlt := effAt_lt_far now s hfar
  have hm0 : marksAt (effAt now s) s = false := by
    unfold marksAt; simp [hne]
  have hm1 : marksAt (effAt now s) (cleared s t') = false := by
    unfold marksAt; simp only [decide_eq_false_iff_not]; show seq.FAR.val ≠ _; omega
  have hhead : headBit (effAt now s) (cleared s t') = headBit (effAt now s) s := by
    have h1 : ¬ ((cleared s t').deferred_at.val = effAt now s) := by
      show ¬ (seq.FAR.val = effAt now s); omega
    exact headBit_congr_iff rfl ⟨fun d => absurd d.1 h1, fun d => absurd d.1 hne⟩
  /- Slot by slot, the cleared table holds the walk's clear of the old row. -/
  have slots : ∀ u : Usize, u.val < n.val → ∃ o o',
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows u = ok o ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' u = ok o' ∧
      o' = o.map (walkRow b) := by
    intro u hu
    obtain ⟨o, _, ho, _⟩ := laws.rows.1 s.rows u
    obtain ⟨o', _, ho', _⟩ := laws.rows.1 t' u
    refine ⟨o, o', ho, ho', ?_⟩
    cases o with
    | some r =>
      have := (hrows' u (walkRow b r)).2 ⟨r, ⟨n, hcnt, hu, ho⟩, rfl⟩
      obtain ⟨_, hn', _, hr'⟩ := this
      rw [ho'] at hr'
      exact ok_inj hr'
    | none =>
      cases o' with
      | none => rfl
      | some r' =>
        exfalso
        obtain ⟨r, ⟨_, hn0, _, hr0⟩, _⟩ := (hrows' u r').1 ⟨n, hcnt', hu, ho'⟩
        rw [hn0] at hcnt
        rw [ho] at hr0
        cases ok_inj hr0
  have hsum : sumRows mem t' (rowSilent (effAt now s) false) =
      sumRows mem s.rows (rowSilent (effAt now s) false) := by
    apply sumRows_congr mem s.rows t' _ n hcnt hcnt'
    intro u hu
    obtain ⟨o, o', ho, ho', rfl⟩ := slots u hu
    refine ⟨o, _, ho, ho', ?_⟩
    cases o with
    | none => rfl
    | some r => simp only [Option.map_some, rowSilent_walkRow]
  refine ⟨?_, hcnt', rfl, rfl, fun i row hi hr => ?_⟩
  · rw [nhSilent_eq, nhSilent_eq, heff, hhead, hm0]
    have hrows : (cleared s t').rows = t' := rfl
    rw [hrows, hm1, hsum]
  · obtain ⟨r, ⟨_, hn0, _, hr0⟩, rfl⟩ := (hrows' i row).1 ⟨n, hcnt', hi, hr⟩
    exact rowPre_walkRow (mem := mem) b (hwf i r hi hr0)

end TcpLayerNoHangs
