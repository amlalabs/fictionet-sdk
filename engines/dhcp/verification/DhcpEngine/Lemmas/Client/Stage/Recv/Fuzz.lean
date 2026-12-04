import DhcpEngine.Lemmas.Client.Stage.Recv.Ack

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
  unfold draw at h
  obtain ⟨x, -, h⟩ := bind_eq_ok _ _ _ h
  by_cases hx : x > upper
  · simp only [hx, ↓reduceIte, Result.ok.injEq] at h
    rw [← h]
  · simp only [hx, ↓reduceIte, Result.ok.injEq] at h
    rw [← h]
    have : ¬ upper.val < x.val := hx
    omega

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
  obtain ⟨srv, t1, t2, ex⟩ := times
  unfold Client.fuzz at hf
  dsimp only at hf hok
  cases t1 with
  | none =>
    rw [Result.ok.injEq] at hf
    subst hf
    exact {
      server := rfl, expires := rfl, times_ok := hok,
      keep_t1 := fun _ => rfl, keep_t2 := fun _ => rfl,
      t1_ge := fun x hx => by simp at hx,
      none_same := fun _ => rfl
    }
  | some a =>
    dsimp only at hf
    cases t2 with
    | none =>
      rw [Result.ok.injEq] at hf
      subst hf
      exact {
        server := rfl, expires := rfl, times_ok := hok,
        keep_t1 := fun _ => rfl, keep_t2 := fun _ => rfl,
        t1_ge := fun x hx => by simp only [Option.some.injEq] at hx; exact ⟨a, rfl, by rw [hx]⟩,
        none_same := fun _ => rfl
      }
    | some b =>
      dsimp only at hf
      cases ex with
      | none =>
        rw [Result.ok.injEq] at hf
        subst hf
        exact {
          server := rfl, expires := rfl, times_ok := hok,
          keep_t1 := fun _ => rfl, keep_t2 := fun _ => rfl,
          t1_ge := fun x hx => by simp only [Option.some.injEq] at hx; exact ⟨a, rfl, by rw [hx]⟩,
          none_same := fun h => by simp at h
        }
      | some e =>
        dsimp only at hf
        have habc : a.val < b.val ∧ b.val < e.val := by
          unfold Dhcp.LeaseTimesOk at hok
          rcases hok with ⟨h12, h23⟩ | ⟨hnone, _, _⟩
          · simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq] at h12 h23
            exact ⟨h12, h23⟩
          · simp at hnone
        obtain ⟨hab, hbe⟩ := habc
        have hba : b >= a := by change a.val ≤ b.val; omega
        have heb : e >= b := by change b.val ≤ e.val; omega
        obtain ⟨first, hfirst, hf⟩ := bind_eq_ok _ _ _ hf
        simp only [hba, ↓reduceIte] at hfirst
        obtain ⟨first', hfirst', hfv⟩ := Library.ok_of_spec
          (U64.sub_spec (x := b) (y := a) (by scalar_tac))
        have h1 := ok_unique hfirst hfirst'
        subst h1
        obtain ⟨second, hsecond, hf⟩ := bind_eq_ok _ _ _ hf
        simp only [heb, ↓reduceIte] at hsecond
        obtain ⟨second', hsecond', hsv⟩ := Library.ok_of_spec
          (U64.sub_spec (x := e) (y := b) (by scalar_tac))
        have h2 := ok_unique hsecond hsecond'
        subst h2
        obtain ⟨smaller, hsm, hf⟩ := bind_eq_ok _ _ _ hf
        have hsmv : smaller.val = min (b.val - a.val) (e.val - b.val) := by
          by_cases h : first <= second
          · simp only [h, ↓reduceIte, Result.ok.injEq] at hsm
            have hle : first.val ≤ second.val := h
            rw [← hsm]; omega
          · simp only [h, ↓reduceIte, Result.ok.injEq] at hsm
            have hgt : ¬ first.val ≤ second.val := h
            rw [← hsm]; omega
        obtain ⟨radius, hrad, hf⟩ := bind_eq_ok _ _ _ hf
        obtain ⟨radius', hrad', hrv⟩ := Library.ok_of_spec
          (U64.div_spec (x := smaller) (y := 4#u64) (by scalar_tac))
        have h3 := ok_unique hrad hrad'
        subst h3
        have hrv' : radius.val = min (b.val - a.val) (e.val - b.val) / 4 := by
          simpa [hsmv] using hrv
        obtain ⟨f, hfz, hf⟩ := bind_eq_ok _ _ _ hf
        have hflt : f.val < min (b.val - a.val) (e.val - b.val) := by
          by_cases hr0 : radius = 0#u64
          · simp only [hr0, ↓reduceIte, Result.ok.injEq] at hfz
            rw [← hfz]
            have : (0#u64).val = 0 := rfl
            omega
          · simp only [hr0, ↓reduceIte] at hfz
            obtain ⟨i, hi, hfz⟩ := bind_eq_ok _ _ _ hfz
            have hrpos : 0 < radius.val := by
              have : radius.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by simpa using h))
              omega
            obtain ⟨i', hi', hiv⟩ := Library.ok_of_spec
              (U64.sub_spec (x := radius) (y := 1#u64) (by scalar_tac))
            have h4 := ok_unique hi hi'
            subst h4
            have hiv' : i.val = radius.val - 1 := by simpa using hiv.1
            have := draw_le EInst hfz
            omega
        obtain ⟨t1', ht1', hf⟩ := bind_eq_ok _ _ _ hf
        have ht1v : a.val ≤ t1'.val ∧ t1'.val ≤ a.val + f.val ∧
            (facts.renewal ≠ none → t1' = a) := by
          cases hren : facts.renewal with
          | none =>
            rw [hren] at ht1'
            have := add_val ht1'
            exact ⟨by omega, by omega, fun h => absurd rfl h⟩
          | some _ =>
            rw [hren, Result.ok.injEq] at ht1'
            subst ht1'
            exact ⟨le_refl _, by omega, fun _ => rfl⟩
        obtain ⟨hlo1, hhi1, hren1⟩ := ht1v
        cases hreb : facts.rebinding with
        | none =>
          rw [hreb] at hf
          dsimp only at hf
          obtain ⟨t2', ht2', hf⟩ := bind_eq_ok _ _ _ hf
          have ht2v := add_val ht2'
          rw [Result.ok.injEq] at hf
          subst hf
          exact {
            server := rfl, expires := rfl
            times_ok := by left; simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]; omega
            keep_t1 := fun h => by simp [hren1 h]
            keep_t2 := fun h => absurd hreb h
            t1_ge := fun x hx => by simp only [Option.some.injEq] at hx; subst hx; exact ⟨a, rfl, hlo1⟩
            none_same := fun h => by simp at h
          }
        | some _ =>
          rw [hreb, Result.ok.injEq] at hf
          subst hf
          exact {
            server := rfl, expires := rfl
            times_ok := by left; simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]; omega
            keep_t1 := fun h => by simp [hren1 h]
            keep_t2 := fun _ => rfl
            t1_ge := fun x hx => by simp only [Option.some.injEq] at hx; subst hx; exact ⟨a, rfl, hlo1⟩
            none_same := fun h => by simp at h
          }

/-- The fuzzed times of a lease that meets `Dhcp.LeaseFrom` still do. -/
theorem fuzz_from {c : Client B M V D W S OFFERS OUT} {entropy : E} {facts : Facts}
    {times fuzzed : Times} {yiaddr : U32} {sentAt : Nat} {ack : Dhcp.Message}
    (hfacts : DhcpEngineValues.FactsMatch facts ack)
    (hfrom : Dhcp.LeaseFrom sentAt ack (DhcpEngineValues.leaseOf yiaddr times))
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hf : Client.fuzz asRef cl inst EInst c entropy facts times = ok fuzzed) :
    Dhcp.LeaseFrom sentAt ack (DhcpEngineValues.leaseOf yiaddr fuzzed) := by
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
        (Dhcp.givenTimer sentAt ack 58 (Dhcp.defaultTimer sentAt 1 2 d))
        (Dhcp.givenTimer sentAt ack 59 (Dhcp.defaultTimer sentAt 7 8 d))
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
