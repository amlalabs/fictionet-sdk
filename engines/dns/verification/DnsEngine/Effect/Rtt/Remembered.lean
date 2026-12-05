import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Rtt.RttForTest

/-! # `Dns::remembered`, the one place proofs read it

`remembered` looks up the RTT cache for the pair `(local, remote)`: the first
row in order for the pair (`Slots::find` with the key `rttForKey`), its slot
(`Slots::slot`), and the value of the row in that slot when the slot is a
row of the cache. `remembered_effect` states a run as `RememberedRun`; it is
the only proof that unfolds `rtt.Dns.remembered`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Rtt

variable {L S A C Q P X : Usize}

/-- What a run of `remembered` for the pair `(loc, rem)` answered. -/
inductive RememberedRun (s : Dns L S A C Q P X) (loc rem : Endpoint) : Option U64 → Prop
  | absent {at_ : Usize}
      (find : slots.Slots.find Rtt.Insts.CoreMarkerCopy
        rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt s.rtts (rttForKey loc rem) = ok at_)
      (past : ¬ at_ < s.rtts.count) :
      RememberedRun s loc rem none
  | outside {at_ slot : Usize}
      (find : slots.Slots.find Rtt.Insts.CoreMarkerCopy
        rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt s.rtts (rttForKey loc rem) = ok at_)
      (within : at_ < s.rtts.count)
      (place : slots.Slots.slot Rtt.Insts.CoreMarkerCopy s.rtts at_ = ok slot)
      (big : ¬ slot < RTT_ROWS) :
      RememberedRun s loc rem none
  | found {at_ slot : Usize} {row : Rtt}
      (find : slots.Slots.find Rtt.Insts.CoreMarkerCopy
        rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt s.rtts (rttForKey loc rem) = ok at_)
      (within : at_ < s.rtts.count)
      (place : slots.Slots.slot Rtt.Insts.CoreMarkerCopy s.rtts at_ = ok slot)
      (small : slot < RTT_ROWS)
      (read : Array.index_usize s.rtts.rows slot = ok row) :
      RememberedRun s loc rem (some row.value)

private theorem remembered_of_run {s : Dns L S A C Q P X} {loc rem : Endpoint}
    {o : Option U64} (run : RememberedRun s loc rem o) :
    rtt.Dns.remembered s loc rem = ok o := by
  cases run with
  | absent find past =>
    unfold rtt.Dns.remembered
    simp only [rttForKey] at find
    simp only [find, bind_ok, bind_tc_ok, past, ↓reduceIte]
  | outside find within place big =>
    unfold rtt.Dns.remembered
    simp only [rttForKey] at find
    simp only [find, bind_ok, bind_tc_ok, within, ↓reduceIte, place, big]
  | found find within place small read =>
    unfold rtt.Dns.remembered
    simp only [rttForKey] at find
    simp only [find, bind_ok, bind_tc_ok, within, ↓reduceIte, place, small, read]

private theorem run_of_remembered {s : Dns L S A C Q P X} {loc rem : Endpoint}
    {o : Option U64} (h : rtt.Dns.remembered s loc rem = ok o) :
    RememberedRun s loc rem o := by
  unfold rtt.Dns.remembered at h
  obtain ⟨at_, find, h⟩ := bind_ok_inv h
  by_cases within : at_ < s.rtts.count
  · simp only [within, ↓reduceIte] at h
    obtain ⟨slot, place, h⟩ := bind_ok_inv h
    by_cases small : slot < RTT_ROWS
    · simp only [small, ↓reduceIte] at h
      obtain ⟨row, read, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      exact .found find within place small read
    · simp only [small, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .outside find within place small
  · simp only [within, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .absent find within

/-- The effect lemma of `Dns::remembered`. -/
theorem remembered_effect (s : Dns L S A C Q P X) (loc rem : Endpoint) (o : Option U64) :
    rtt.Dns.remembered s loc rem = ok o ↔ RememberedRun s loc rem o :=
  ⟨run_of_remembered, remembered_of_run⟩

end DnsEffect.Rtt
