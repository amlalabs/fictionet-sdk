import RttSpec
import TcpLayer.Inv.TopInv.RowDefs.WholeRto

/-! # A host's stored timeout stays at or below the whole one

Each lemma follows the timeout a host stores through one kind of entry. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerRtoWhole
variable {Message : Type}

/-- An entry that is no sample and does not back the timer off leaves the timeout, or sets it to the
exact one. A host whose timeout is between the two is so after it, if it keeps its own or takes the
exact one. -/
theorem below_of_quiet {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)} {e : Entry Message}
    {rto rto' : Rat} (quiet : ∀ t r, e ≠ .rtt t r)
    (kept : (rtoAfter p a (tr ++ [e])).backoffs ≤ (rtoAfter p a tr).backoffs)
    (above : (rtoAfter p a tr).rto ≤ rto) (below : rto ≤ wholeRto p a tr)
    (next : (rtoAfter p a (tr ++ [e])).rto = (rtoAfter p a tr).rto ∧ rto' = rto ∨
      rto' = (rtoAfter p a (tr ++ [e])).rto) :
    rto' ≤ wholeRto p a (tr ++ [e]) := by
  rw [wholeRto_snoc, ite_eq_right (Nat.not_lt.mpr kept)]
  have held : rto' ≤ if (rtoAfter p a (tr ++ [e])).rto = (rtoAfter p a tr).rto then wholeRto p a tr
      else (rtoAfter p a (tr ++ [e])).rto := by
    split
    · rename_i same
      rcases next with ⟨-, rfl⟩ | rfl
      · exact below
      · rw [same]; exact le_trans above below
    · rename_i moved
      rcases next with ⟨same, -⟩ | rfl
      · exact absurd same moved
      · exact le_refl _
  cases e <;> first | exact held | exact absurd rfl (quiet _ _)

/-- The segment that starts data raises a short SYN timeout to three seconds in both. -/
theorem below_of_data {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)} {x : Rx} {m : RecvMore}
    {rto rto' : Rat}
    (exact : (rtoAfter p a (tr ++ [.received x m])).rto =
      if (rtoAfter p a tr).shortSyn then 3000 else (rtoAfter p a tr).rto)
    (above : (rtoAfter p a tr).rto ≤ rto) (below : rto ≤ wholeRto p a tr)
    (next : rto' = if (rtoAfter p a tr).shortSyn then 3000 else rto) :
    rto' ≤ wholeRto p a (tr ++ [.received x m]) := by
  refine below_of_quiet (fun _ _ same => nomatch same) ?_ above below ?_
  · rw [rtoAfter_snoc]
    unfold rtoStep
    dsimp only
    split <;> exact Nat.le_refl _
  · cases short : (rtoAfter p a tr).shortSyn
    · exact Or.inl ⟨by simpa [short] using exact, by simpa [short] using next⟩
    · exact Or.inr (by rw [next, exact]; simp only [short, ↓reduceIte])

/-- A timer that runs out doubles both. -/
theorem below_of_backoff {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)} {e : Entry Message}
    {rto rto' cap : Rat} (capped : p.cap = some cap)
    (backed : (rtoAfter p a tr).backoffs < (rtoAfter p a (tr ++ [e])).backoffs)
    (below : rto ≤ wholeRto p a tr) (doubled : rto' = min cap (2 * rto)) :
    rto' ≤ wholeRto p a (tr ++ [e]) := by
  rw [wholeRto_snoc, ite_eq_left backed, capped, doubled]
  change min cap (2 * rto) ≤ min (2 * wholeRto p a tr) cap
  rw [min_comm]
  exact min_le_min (by linarith) (le_refl _)

/-- The timeout a finite estimate gives is at most the measured one. -/
theorem timeout_le_measured (p : RtoProfile) (cfg : RttSpec.Tcp.Config.Checked)
    (granularity : p.granularity = (cfg.val.granularity : Rat))
    (floor : p.floor = (cfg.val.minimum : Rat))
    (cap : p.cap = cfg.val.maximum.map (fun n => (n : Rat)))
    {bounds : RttSpec.Precision.Estimate} {srtt rttvar : Rat} (contains : bounds.Contains srtt rttvar)
    (tight : bounds.Tight) (kept : RttSpec.Precision.Unrounded bounds srtt rttvar) :
    (RttSpec.Precision.timeout cfg bounds : Rat) ≤ measuredRto p srtt rttvar := by
  have boundCompatible (duration : Rat) : p.bound duration = RttSpec.Tcp.bound cfg duration := by
    unfold RtoProfile.bound RttSpec.Tcp.bound
    rw [floor, cap]
    cases cfg.val.maximum <;> rfl
  have nonneg := contains.1.nonneg
  have nonneg' := contains.2.nonneg
  unfold measuredRto
  rw [boundCompatible, granularity]
  split
  · rename_i whole
    obtain ⟨n, mean⟩ := RttSpec.Precision.Whole.nat ⟨srtt.num, (Rat.intCast_num_of_den_eq_one whole.1).symm⟩ nonneg
    obtain ⟨m, variance⟩ := RttSpec.Precision.Whole.nat
      ⟨(4 * rttvar).num, (Rat.intCast_num_of_den_eq_one whole.2).symm⟩ (by linarith)
    exact le_of_eq (RttSpec.Precision.timeout_whole cfg kept mean variance)
  · have above : RttSpec.Tcp.rawRto cfg srtt rttvar + 1 / 1000 ≤
        ((RttSpec.Tcp.rawRto cfg srtt rttvar + 1 / 1000).ceil : Rat) := Rat.le_ceil
    have positive : 0 ≤ RttSpec.Tcp.rawRto cfg srtt rttvar := by
      unfold RttSpec.Tcp.rawRto
      have : (0 : Rat) ≤ (cfg.val.granularity : Rat) := Nat.cast_nonneg _
      have := le_max_left (cfg.val.granularity : Rat) (4 * rttvar)
      linarith
    obtain ⟨c, natural⟩ : ∃ c : Nat, (RttSpec.Tcp.rawRto cfg srtt rttvar + 1 / 1000).ceil = c :=
      Int.eq_ofNat_of_zero_le (by
        have : (0 : Rat) ≤ ((RttSpec.Tcp.rawRto cfg srtt rttvar + 1 / 1000).ceil : Rat) := by linarith
        exact_mod_cast this)
    change _ ≤ RttSpec.Tcp.bound cfg ((RttSpec.Tcp.rawRto cfg srtt rttvar + 1 / 1000).ceil : Rat)
    rw [natural] at above ⊢
    have := RttSpec.Precision.timeout_near cfg contains tight (c := c) (by exact_mod_cast above)
    exact_mod_cast this

/-- After a sample the timeout of the stored estimate is at most the whole one. -/
theorem below_of_sample {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)} {t r : Nat}
    (cfg : RttSpec.Tcp.Config.Checked)
    (granularity : p.granularity = (cfg.val.granularity : Rat))
    (floor : p.floor = (cfg.val.minimum : Rat))
    (cap : p.cap = cfg.val.maximum.map (fun n => (n : Rat)))
    (restarted : (rtoAfter p a (tr ++ [.rtt t r])).backoffs = 0)
    {bounds : RttSpec.Precision.Estimate}
    (contains : RttSpec.Precision.ContainsEstimate (some bounds) (rtoAfter p a (tr ++ [.rtt t r])).estimate) :
    (RttSpec.Precision.timeout cfg bounds : Rat) ≤ wholeRto p a (tr ++ [.rtt t r]) := by
  rw [wholeRto_snoc, ite_eq_right (by omega)]
  cases measured : (rtoAfter p a (tr ++ [.rtt t r])).estimate with
  | none => simp [RttSpec.Precision.ContainsEstimate, measured] at contains
  | some pair =>
    rw [measured] at contains
    exact timeout_le_measured p cfg granularity floor cap contains.1 contains.2.1 contains.2.2

end TcpLayerRtoWhole
