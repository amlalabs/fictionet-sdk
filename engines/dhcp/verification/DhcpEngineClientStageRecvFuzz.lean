import DhcpEngineClientStageRecvAck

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

/-- `Client.fuzz` from an `ok` result (see the module comment). -/
theorem fuzz_frame {c : Client B M V D W S OFFERS OUT} {entropy : E} {facts : Facts}
    {times fuzzed : Times}
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hf : Client.fuzz asRef cl inst EInst c entropy facts times = ok fuzzed) :
    fuzzed.server = times.server ∧ fuzzed.expires = times.expires ∧
      Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
        (fuzzed.expires.map UScalar.val) ∧
      (facts.renewal ≠ none → fuzzed.t1 = times.t1) ∧
      (facts.rebinding ≠ none → fuzzed.t2 = times.t2) ∧
      (∀ x, fuzzed.t1 = some x → ∃ a, times.t1 = some a ∧ a.val ≤ x.val) ∧
      (times.t1 = none ∨ times.t2 = none → fuzzed = times) := by
  obtain ⟨srv, t1, t2, ex⟩ := times
  unfold Client.fuzz at hf
  dsimp only at hf hok
  cases t1 with
  | none =>
    rw [Result.ok.injEq] at hf
    subst hf
    refine ⟨rfl, rfl, hok, fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl⟩
    intro x hx
    simp at hx
  | some a =>
    dsimp only at hf
    cases t2 with
    | none =>
      rw [Result.ok.injEq] at hf
      subst hf
      refine ⟨rfl, rfl, hok, fun _ => rfl, fun _ => rfl, fun x hx => ?_, fun _ => rfl⟩
      simp only [Option.some.injEq] at hx
      exact ⟨a, rfl, by rw [hx]⟩
    | some b =>
      dsimp only at hf
      cases ex with
      | none =>
        rw [Result.ok.injEq] at hf
        subst hf
        refine ⟨rfl, rfl, hok, fun _ => rfl, fun _ => rfl, fun x hx => ?_, fun h => ?_⟩
        · simp only [Option.some.injEq] at hx
          exact ⟨a, rfl, by rw [hx]⟩
        · simp at h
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
          refine ⟨rfl, rfl, ?_, fun h => by simp [hren1 h], fun h => absurd rfl h, ?_,
            fun h => by simp at h⟩
          · left
            simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
            omega
          · intro x hx
            simp only [Option.some.injEq] at hx
            subst hx
            exact ⟨a, rfl, hlo1⟩
        | some _ =>
          rw [hreb, Result.ok.injEq] at hf
          subst hf
          refine ⟨rfl, rfl, ?_, fun h => by simp [hren1 h], fun _ => rfl, ?_, fun h => by simp at h⟩
          · left
            simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
            omega
          · intro x hx
            simp only [Option.some.injEq] at hx
            subst hx
            exact ⟨a, rfl, hlo1⟩

/-- The fuzzed times of a lease that meets `Dhcp.LeaseFrom` still do. -/
theorem fuzz_from {c : Client B M V D W S OFFERS OUT} {entropy : E} {facts : Facts}
    {times fuzzed : Times} {yiaddr : U32} {sentAt : Nat} {ack : Dhcp.Message}
    (hfacts : DhcpEngineValues.FactsMatch facts ack)
    (hfrom : Dhcp.LeaseFrom sentAt ack (DhcpEngineValues.leaseOf yiaddr times))
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hf : Client.fuzz asRef cl inst EInst c entropy facts times = ok fuzzed) :
    Dhcp.LeaseFrom sentAt ack (DhcpEngineValues.leaseOf yiaddr fuzzed) := by
  obtain ⟨-, -, hren58, hreb59, -⟩ := hfacts
  obtain ⟨haddr, hsid, hus, hexp, ht1, ht2, -, hhost, hafter⟩ := hfrom
  obtain ⟨hsrv, hfexp, hfok, hft1, hft2, hfmono, hsame⟩ := fuzz_frame asRef cl inst EInst hok hf
  have hl : ∀ (x : Times), (DhcpEngineValues.leaseOf yiaddr x).server = UInt32.ofNat x.server.val ∧
      (DhcpEngineValues.leaseOf yiaddr x).t1 = x.t1.map UScalar.val ∧
      (DhcpEngineValues.leaseOf yiaddr x).t2 = x.t2.map UScalar.val ∧
      (DhcpEngineValues.leaseOf yiaddr x).expiry = x.expires.map UScalar.val ∧
      (DhcpEngineValues.leaseOf yiaddr x).addr = UInt32.ofNat yiaddr.val := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨haddr, ?_, hus, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hl fuzzed).1, hsrv]; exact hsid
  · rw [(hl fuzzed).2.2.2.1, hfexp]
    rw [(hl times).2.2.2.1] at hexp
    cases h51 : ack.durationOpt 51 with
    | none => rw [h51] at hexp; exact hexp
    | some d =>
      rw [h51] at hexp
      cases d with
      | seconds n => exact hexp
      | infinity =>
        refine ⟨hexp.1, fun h58 => ?_, fun h59 => ?_⟩
        · have h1 := hexp.2.1 h58
          rw [(hl times).2.1] at h1
          have ht1n : times.t1 = none := by
            cases ht : times.t1 with
            | none => rfl
            | some y => rw [ht] at h1; cases h1
          rw [hsame (Or.inl ht1n)]
          exact hexp.2.1 h58
        · have h2 := hexp.2.2 h59
          rw [(hl times).2.2.1] at h2
          have ht2n : times.t2 = none := by
            cases ht : times.t2 with
            | none => rfl
            | some y => rw [ht] at h2; cases h2
          rw [hsame (Or.inr ht2n)]
          exact hexp.2.2 h59
  · intro d hd
    have hre : facts.renewal ≠ none := by
      intro hn; rw [hn] at hren58; rw [hd] at hren58; cases hren58
    rw [(hl fuzzed).2.1, hft1 hre, ← (hl times).2.1]
    exact ht1 d hd
  · intro d hd
    have hre : facts.rebinding ≠ none := by
      intro hn; rw [hn] at hreb59; rw [hd] at hreb59; cases hreb59
    rw [(hl fuzzed).2.2.1, hft2 hre, ← (hl times).2.2.1]
    exact ht2 d hd
  · rw [(hl fuzzed).2.1, (hl fuzzed).2.2.1, (hl fuzzed).2.2.2.1]
    exact hfok
  · rw [(hl fuzzed).1, hsrv]; exact hhost
  · intro t ht
    rw [(hl fuzzed).2.1] at ht
    cases hx : fuzzed.t1 with
    | none => rw [hx] at ht; cases ht
    | some x =>
      rw [hx, Option.map_some, Option.some.injEq] at ht
      obtain ⟨a, ha, hax⟩ := hfmono x hx
      have := hafter a.val (by rw [(hl times).2.1, ha]; rfl)
      omega

end Fuzz

end DhcpClientRecv
