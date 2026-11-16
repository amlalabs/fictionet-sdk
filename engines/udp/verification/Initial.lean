import Engine

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine

namespace UdpInitial

variable {P B : Type} {N M : Usize}

/-- The settings `new` accepts: the ephemeral range inside 1024..65535 and
ordered, room for at least one ICMP error report per binding, and a
binding's datagram budget and reports within its `M` rows. -/
def Valid (c : Config) (M : Usize) : Prop :=
  1024 ≤ c.ephemeral_low.val ∧ c.ephemeral_low.val ≤ c.ephemeral_high.val ∧
    0 < c.report_capacity.val ∧ c.receive_buffer.val / 8 + c.report_capacity.val ≤ M.val

/-- Every configuration returns normally; precisely the valid settings
produce an empty engine. -/
theorem new_spec (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8))
    (c : Config) (ip : P) :
    ∃ o, Udp.new N M ipI asRef c ip = ok o ∧
      (o.isSome = true ↔ Valid c M) ∧
      ∀ s, o = some s → s.ip = ip ∧ s.config = c ∧
        s.bindings.rows.val = List.replicate N.val none ∧
        s.answer = none ∧ s.pending = none ∧ s.report = none ∧
        s.report_turn = false ∧ s.drops.val = List.replicate 13 0#u64 := by
  unfold Udp.new
  by_cases hlo : c.ephemeral_low < 1024#u16
  · have hv := (UScalar.lt_equiv _ _).mp hlo
    refine ⟨none, by simp [hlo], ?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Valid]
    simp at hv
    omega
  · have hv : 1024 ≤ c.ephemeral_low.val := by
      have hn : ¬ c.ephemeral_low.val < 1024 :=
        fun h => hlo ((UScalar.lt_equiv _ _).mpr h)
      omega
    simp only [hlo, ↓reduceIte]
    by_cases hhi : c.ephemeral_low > c.ephemeral_high
    · have hh := (UScalar.lt_equiv _ _).mp hhi
      refine ⟨none, by simp [hhi], ?_, by simp⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Valid]
      omega
    · have hh : c.ephemeral_low.val ≤ c.ephemeral_high.val := by
        have hn : ¬ c.ephemeral_high.val < c.ephemeral_low.val :=
          fun h => hhi ((UScalar.lt_equiv _ _).mpr h)
        omega
      simp only [hhi, ↓reduceIte]
      by_cases hz : c.report_capacity = 0#usize
      · have hzv : c.report_capacity.val = 0 := by rw [hz]; rfl
        refine ⟨none, by simp [hz], ?_, by simp⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Valid]
        omega
      · have hzv : 0 < c.report_capacity.val := by
          have : c.report_capacity.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
          omega
        simp only [hz, ↓reduceIte]
        by_cases hcm : c.report_capacity > M
        · have hc := (UScalar.lt_equiv _ _).mp hcm
          refine ⟨none, by simp [hcm], ?_, by simp⟩
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Valid]
          omega
        · have hc : c.report_capacity.val ≤ M.val := by
            have hn : ¬ M.val < c.report_capacity.val :=
              fun h => hcm ((UScalar.lt_equiv _ _).mpr h)
            omega
          simp only [hcm, ↓reduceIte]
          obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (Usize.div_spec
            (x := c.receive_buffer) (y := fictionet_proto_udp.udp.HEADER_LEN)
            (by rw [header_len_val]; decide))
          rw [header_len_val] at hqv
          obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec (Usize.sub_spec
            (x := M) (y := c.report_capacity) hc)
          simp only [hq, hm, bind_ok]
          by_cases hroom : q > m
          · have hr := (UScalar.lt_equiv _ _).mp hroom
            refine ⟨none, by simp [hroom], ?_, by simp⟩
            simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Valid]
            omega
          · have hr : c.receive_buffer.val / 8 + c.report_capacity.val ≤ M.val := by
              have hn : ¬ m.val < q.val := fun h => hroom ((UScalar.lt_equiv _ _).mpr h)
              omega
            obtain ⟨t, ht, htv⟩ := TableProofs.new_spec Binding (Inbox B M) N
            refine ⟨_, by simp only [hroom, ↓reduceIte, ht, bind_ok]; rfl, ?_, ?_⟩
            · exact ⟨fun _ => ⟨hv, hh, hzv, hr⟩, fun _ => rfl⟩
            · intro s hs
              cases hs
              exact ⟨rfl, rfl, htv, rfl, rfl, rfl, rfl, rfl⟩

/-- Construction witnesses the relation to the specification's initial
state, so the invariant used by transition proofs is inhabited. -/
theorem new_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (c : Config) (ip : P)
    (addresses : List UdpSpec.Address) (svc : UdpSpec.IpServices) (hc : Valid c M) :
    ∃ s, Udp.new N M ipI asRef c ip = ok (some s) ∧ s.ip = ip ∧
      Rel bytes s (UdpSpec.initial addresses svc c.receive_buffer.val c.report_capacity.val
        ⟨port c.ephemeral_low, port c.ephemeral_high, hc.1, hc.2.1⟩
        c.report_unreachable c.require_checksum N.val) := by
  obtain ⟨o, ho, hv, hs⟩ := new_spec (N := N) (M := M) ipI asRef c ip
  have hon := hv.mpr hc
  cases o with
  | none => cases hon
  | some s =>
    obtain ⟨hip, hcfg, ht, ha, hp, hr, hturn, hd⟩ := hs s rfl
    refine ⟨s, ho, hip, ?_⟩
    have hrows : ∀ x ∈ s.bindings.rows.val, x = none := by simp [ht]
    have hb : BoundRel s.bindings [] := by
      refine ⟨fun b => ?_, ?_, by simp⟩
      · simp only [List.not_mem_nil, iff_false]
        rintro ⟨i, hi, hk⟩
        rw [hrows _ (List.getElem_mem hi)] at hk
        cases hk
      · intro i j hi hj k hk _
        rw [hrows _ (List.getElem_mem hi)] at hk
        cases hk
    refine ⟨hb, by simp [UdpSpec.initial], ?_, ?_, rfl, ?_, hc.2.2.2, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hrows x hx]; trivial
    · intro b _; rfl
    · simp [UdpSpec.initial, hcfg]
    · simp [UdpSpec.initial]
    · simp [UdpSpec.initial, hcfg, port]
    · simp [UdpSpec.initial, hcfg, port]
    · simp [UdpSpec.initial, hcfg]
    · simp [UdpSpec.initial, hcfg]
    · simp [UdpSpec.initial, ha]
    · simp [IpRel, UdpSpec.initial, hp, hr, hturn]
    · intro r
      cases r <;> simp [hd, UdpSpec.initial, slot]
    · simp [UdpSpec.initial, hcfg]
    · simp [UdpSpec.initial]

#print axioms new_spec
#print axioms new_refines

end UdpInitial
