import DhcpEngine.Lemmas.Client.Stage.Recv.Ack
import DhcpEngine.Effect.Client.Fuzz

/-! # The fuzzed lease times of an accepted DHCPACK

`Client.fuzz` moves the default T1 and T2 of a lease later by a random
amount below a quarter of the gaps around T2. From an `ok` result
(`fuzz_frame`): the server and expiry stay, a T1 or T2 the server gave
stays, the times stay in order, and T1 does not move earlier. With
`fuzz_from`, the fuzzed lease still meets `Dhcp.LeaseFrom`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes ScratchLawful)

namespace DhcpClientRecv

open DhcpClientView

section Fuzz

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `draw` gives at most its bound. -/
theorem draw_le {entropy : E} {index upper f : U64} (h : draw EInst entropy index upper = ok f) :
    f.val ≤ upper.val := by
  obtain ⟨x, -, hf⟩ := DhcpEffect.draw_ok h
  rw [hf]; exact Nat.min_le_right _ _

/-- Frame facts for `Client.fuzz`: preserves `server`, `expires`, `LeaseTimesOk`,
explicit T1/T2 timers, and monotonicity of T1. -/
structure FuzzFrame (facts : Facts) (times fuzzed : Times) : Prop where
  server : fuzzed.server = times.server
  expires : fuzzed.expires = times.expires
  times_ok : Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
    (fuzzed.expires.map UScalar.val)
  keep_t1 : facts.renewal ≠ none → fuzzed.t1 = times.t1
  keep_t2 : facts.rebinding ≠ none → fuzzed.t2 = times.t2
  t1_ge : ∀ x, fuzzed.t1 = some x → ∃ a, times.t1 = some a ∧ a.val ≤ x.val
  none_same : times.t1 = none ∨ times.t2 = none → fuzzed = times

/-- `Client.fuzz` from an `ok` result (see the module comment). -/
theorem fuzz_frame {c : Client B M V D W S OFFERS OUT} {entropy : E} {facts : Facts}
    {times fuzzed : Times}
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hf : Client.fuzz asRef cl inst EInst c entropy facts times = ok fuzzed) :
    FuzzFrame facts times fuzzed := by
  cases (DhcpEffect.fuzz_effect asRef cl inst EInst c entropy facts times fuzzed).mp hf with
  | unset _ =>
    exact {
      server := rfl, expires := rfl, times_ok := hok,
      keep_t1 := fun _ => rfl, keep_t2 := fun _ => rfl,
      t1_ge := fun x hx => ⟨x, hx, le_refl _⟩,
      none_same := fun _ => rfl
    }
  | fuzzed a b e f t1 t2 h1 h2 h3 amount ht1 ht2 =>
    obtain ⟨srv, t1o, t2o, exo⟩ := times
    dsimp only at h1 h2 h3 hok
    subst h1 h2 h3
    have habc : a.val < b.val ∧ b.val < e.val := by
      unfold Dhcp.LeaseTimesOk at hok
      rcases hok with ⟨h12, h23⟩ | ⟨hnone, _, _⟩
      · simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq] at h12 h23
        exact ⟨h12, h23⟩
      · simp at hnone
    obtain ⟨hab, hbe⟩ := habc
    have hflt : f.val < min (b.val - a.val) (e.val - b.val) := by
      have hr : DhcpEffect.fuzzRadius a b e = min (b.val - a.val) (e.val - b.val) / 4 := rfl
      cases amount with
      | still _ =>
        have : (0#u64).val = 0 := rfl
        omega
      | drawn i _ _ hi hd =>
        have := draw_le EInst hd
        omega
    have hf1 : t1.val ≤ a.val + f.val ∧ a.val ≤ t1.val := by
      rw [ht1]; unfold DhcpEffect.fuzzedBy; split <;> omega
    have hf2 : t2.val ≤ b.val + f.val ∧ b.val ≤ t2.val := by
      rw [ht2]; unfold DhcpEffect.fuzzedBy; split <;> omega
    exact {
      server := rfl, expires := rfl
      times_ok := by
        left; simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]; omega
      keep_t1 := fun hn => by
        have : t1 = a := UScalar.eq_of_val_eq (by
          rw [ht1]; unfold DhcpEffect.fuzzedBy
          cases hren : facts.renewal with
          | none => exact absurd hren hn
          | some _ => rfl)
        rw [this]
      keep_t2 := fun hn => by
        have : t2 = b := UScalar.eq_of_val_eq (by
          rw [ht2]; unfold DhcpEffect.fuzzedBy
          cases hreb : facts.rebinding with
          | none => exact absurd hreb hn
          | some _ => rfl)
        rw [this]
      t1_ge := fun x hx => by
        simp only [Option.some.injEq] at hx; subst hx; exact ⟨a, rfl, hf1.2⟩
      none_same := fun h => by simp at h
    }

/-- The fuzzed times of a lease that meets `Dhcp.LeaseFromWithMin` still do. -/
theorem fuzz_from {c : Client B M V D W S OFFERS OUT} {entropy : E} {facts : Facts}
    {times fuzzed : Times} {yiaddr : U32} {minLease sentAt : Nat} {ack : Dhcp.Message}
    (hfacts : DhcpEngineValues.FactsMatch facts ack)
    (hfrom : Dhcp.LeaseFromWithMin minLease sentAt ack (DhcpEngineValues.leaseOf yiaddr times))
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hf : Client.fuzz asRef cl inst EInst c entropy facts times = ok fuzzed) :
    Dhcp.LeaseFromWithMin minLease sentAt ack (DhcpEngineValues.leaseOf yiaddr fuzzed) := by
  have hren58 := hfacts.renewal
  have hreb59 := hfacts.rebinding
  obtain ⟨haddr, hsid, hus, hrest⟩ := hfrom
  obtain ⟨hexp, hdur, hhost⟩ := hrest
  obtain ⟨d, hd, hA, ⟨hB, -⟩⟩ := hdur
  have hff := fuzz_frame asRef cl inst EInst hok hf
  have hsrv := hff.server
  have hfexp := hff.expires
  have hfok := hff.times_ok
  have hft1 := hff.keep_t1
  have hft2 := hff.keep_t2
  have hsame := hff.none_same
  refine ⟨haddr, by simpa [DhcpEngineValues.leaseOf, hsrv] using hsid, hus, ⟨?_,
    ⟨d, hd, ?_, ⟨?_, Or.inl (by simpa [DhcpEngineValues.leaseOf] using hfok)⟩⟩,
    by simpa [DhcpEngineValues.leaseOf, hsrv] using hhost⟩⟩
  · simpa [DhcpEngineValues.leaseOf, hfexp] using hexp
  · intro hin
    have hin' : Dhcp.LeaseTimesOk
        (Dhcp.givenTimer sentAt ack 58 (Dhcp.defaultTimer sentAt 1 2 (Dhcp.floorDuration minLease d)))
        (Dhcp.givenTimer sentAt ack 59 (Dhcp.defaultTimer sentAt 7 8 (Dhcp.floorDuration minLease d)))
        (DhcpEngineValues.leaseOf yiaddr times).expiry := by
      simpa [DhcpEngineValues.leaseOf, hfexp] using hin
    obtain ⟨h1, h2⟩ := hA hin'
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hne : facts.renewal ≠ none := by
        intro h; rw [h] at hren58; rw [hx] at hren58; cases hren58
      simpa [DhcpEngineValues.leaseOf, hft1 hne] using h1 x hx
    · have hne : facts.rebinding ≠ none := by
        intro h; rw [h] at hreb59; rw [hx] at hreb59; cases hreb59
      simpa [DhcpEngineValues.leaseOf, hft2 hne] using h2 x hx
  · intro hinf
    obtain ⟨b1, b2⟩ := hB hinf
    refine ⟨fun h58 => ?_, fun h59 => ?_⟩
    · have ht1n : times.t1 = none := by
        have := b1 h58
        simp only [DhcpEngineValues.leaseOf, Option.map_eq_none_iff] at this
        exact this
      rw [hsame (Or.inl ht1n)]
      exact b1 h58
    · have ht2n : times.t2 = none := by
        have := b2 h59
        simp only [DhcpEngineValues.leaseOf, Option.map_eq_none_iff] at this
        exact this
      rw [hsame (Or.inr ht2n)]
      exact b2 h59

end Fuzz

end DhcpClientRecv
